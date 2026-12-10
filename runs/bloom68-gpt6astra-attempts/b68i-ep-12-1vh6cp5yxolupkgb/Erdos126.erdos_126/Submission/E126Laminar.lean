import Submission.E126Interfaces
import Mathlib.Data.List.NodupEquivFin

/-! Every finite laminar family admits a simultaneous interval ordering. -/
namespace E126Architecture
open Finset Interfaces

variable {I : Type*} [DecidableEq I]

/-- A laminar family can be made into contiguous sublists of any ambient finite set.
The induction removes a maximal carrier and concatenates its inside and outside. -/
theorem laminar_list (C : Finset (Finset I)) (hC : IsLaminar C)
    (S : Finset I) (hS : ∀ s ∈ C, s ⊆ S) :
    ∃ l : List I, l.Nodup ∧ l.toFinset = S ∧
      ∀ s ∈ C, ∃ a d e : List I, l = a ++ d ++ e ∧ d.toFinset = s := by
  classical
  induction C using Finset.strongInductionOn generalizing S with
  | _ C ih =>
    by_cases hn : C.Nonempty
    · obtain ⟨c, hc, hmax⟩ := C.exists_max_image Finset.card hn
      let A := (C.erase c).filter (fun s ↦ s ⊆ c)
      let B := (C.erase c).filter (fun s ↦ Disjoint s c)
      have hAC : A ⊆ C := fun s hs ↦ (mem_erase.mp (mem_filter.mp hs).1).2
      have hBC : B ⊆ C := fun s hs ↦ (mem_erase.mp (mem_filter.mp hs).1).2
      have hAl : IsLaminar A := fun s hs t ht ↦ hC s (hAC hs) t (hAC ht)
      have hBl : IsLaminar B := fun s hs t ht ↦ hC s (hBC hs) t (hBC ht)
      have hAlt : A ⊂ C := (ssubset_iff_subset_ne).mpr ⟨hAC, by
        intro he; have : c ∈ A := he ▸ hc; simp [A] at this⟩
      have hBlt : B ⊂ C := (ssubset_iff_subset_ne).mpr ⟨hBC, by
        intro he; have : c ∈ B := he ▸ hc; simp [B] at this⟩
      obtain ⟨l₁, hn₁, he₁, ho₁⟩ := ih A hAlt hAl c (fun s hs ↦ (mem_filter.mp hs).2)
      have hBS : ∀ s ∈ B, s ⊆ S \ c := by
        intro s hs x hx
        exact mem_sdiff.mpr ⟨hS s (hBC hs) hx,
          fun hxc ↦ Finset.disjoint_left.mp (mem_filter.mp hs).2 hx hxc⟩
      obtain ⟨l₂, hn₂, he₂, ho₂⟩ := ih B hBlt hBl (S \ c) hBS
      refine ⟨l₁ ++ l₂, List.nodup_append.mpr ⟨hn₁, hn₂, ?_⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        subst y
        have hx₁ : x ∈ c := he₁ ▸ List.mem_toFinset.mpr hx
        have hx₂ : x ∈ S \ c := he₂ ▸ List.mem_toFinset.mpr hy
        exact (mem_sdiff.mp hx₂).2 hx₁
      · rw [List.toFinset_append, he₁, he₂]
        exact union_sdiff_of_subset (hS c hc)
      · intro s hs
        by_cases hsc : s = c
        · subst s
          exact ⟨[], l₁, l₂, by simp, he₁⟩
        have hsplit : s ⊆ c ∨ Disjoint s c := by
          rcases hC s hs c hc with h | h | h
          · exact Or.inl h
          · exact False.elim (hsc (Finset.eq_of_subset_of_card_le h (hmax s hs)).symm)
          · exact Or.inr h
        rcases hsplit with h | h
        · obtain ⟨a, d, e, hl, hd⟩ := ho₁ s (by simp [A, hsc, hs, h])
          exact ⟨a, d, e ++ l₂, by simp [hl, List.append_assoc], hd⟩
        · obtain ⟨a, d, e, hl, hd⟩ := ho₂ s (by simp [B, hsc, hs, h])
          exact ⟨l₁ ++ a, d, e, by simp [hl, List.append_assoc], hd⟩
    · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst C
      exact ⟨S.toList, S.nodup_toList, by simp, by simp⟩

omit [DecidableEq I] in
/-- Membership in an infix of a duplicate-free list is exactly an index interval. -/
lemma mem_middle_iff (a d e : List I) (hn : (a ++ d ++ e).Nodup)
    (j : Fin (a ++ d ++ e).length) :
    (a ++ d ++ e).get j ∈ d ↔ a.length ≤ j.val ∧ j.val < a.length + d.length := by
  have hget (r : ℕ) (hr : r < d.length) :
      (a ++ d ++ e)[a.length + r]'(by simp only [List.length_append]; omega) = d[r] := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp
  constructor
  · intro hj
    obtain ⟨r, hr, he⟩ := List.getElem_of_mem hj
    have hidx : j.val = a.length + r := by
      apply (List.getElem_inj hn).mp
      change (a ++ d ++ e)[j.val] = _
      rw [hget r hr, he]
      rfl
    omega
  · intro hj
    have hr : j.val - a.length < d.length := by omega
    have he : j.val = a.length + (j.val - a.length) := by omega
    have hval : (a ++ d ++ e).get j = d[j.val - a.length] := by
      change (a ++ d ++ e)[j.val] = _
      simpa only [← he] using hget (j.val - a.length) hr
    rw [hval]
    exact List.getElem_mem _

/-- Generic interval-order theorem, including empty carriers and the empty vertex type. -/
theorem laminar_intervalOrder [Fintype I] (C : Finset (Finset I)) (hC : IsLaminar C) :
    Nonempty (IntervalOrder C) := by
  classical
  obtain ⟨l, hn, hu, hi⟩ := laminar_list C hC univ (fun s _ ↦ subset_univ s)
  have hlen : l.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup hn, hu, card_univ]
  let E : Fin (Fintype.card I) ≃ I :=
    (finCongr hlen.symm).trans (hn.getEquivOfForallMemList l (by
      intro x; apply List.mem_toFinset.mp; rw [hu]; exact mem_univ x))
  refine ⟨⟨E, ?_⟩⟩
  intro s hs
  obtain ⟨a, d, e, hl, hd⟩ := hi s hs
  refine ⟨a.length, a.length + d.length, by omega, ?_, ?_⟩
  · rw [← hlen, hl, List.length_append, List.length_append]
    omega
  · intro j
    have heval : E j = l.get ⟨j.val, by omega⟩ := rfl
    rw [heval, ← hd, List.mem_toFinset]
    subst l
    exact mem_middle_iff a d e hn ⟨j.val, by omega⟩

end E126Architecture
