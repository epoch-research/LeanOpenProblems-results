import Submission.BipOrient

/-! A shortest positive return to a vertex along the transition permutation gives a
contiguous simple cycle, whose unordered edge set is exactly `cycleEdges` of its word. -/
namespace EG184.BipProof
open Finset Function

private def word (f : ℕ → ℕ) (k : ℕ) := List.ofFn (fun i : Fin k => f i.val)

private lemma word_cons (f : ℕ → ℕ) (k : ℕ) :
    word f (k+1) = f 0 :: word (fun i => f (i+1)) k := List.ofFn_succ

private lemma word_snoc (f : ℕ → ℕ) (k : ℕ) : word f (k+1) = word f k ++ [f k] := by
  rw [word,List.ofFn_succ',List.concat_eq_append]; rfl

private lemma mem_path_word (e : Edge) (f : ℕ → ℕ) (k : ℕ) :
    e ∈ pathEdges (word f (k+1)) ↔ ∃ i < k, e = s(f i,f (i+1)) := by
  induction k generalizing f with
  | zero => simp [word,pathEdges]
  | succ k ih =>
    have hcons : pathEdges (word f (k+1+1)) =
        insert s(f 0,f 1) (pathEdges (word (fun i => f (i+1)) (k+1))) := by
      rw [word_cons f,word_cons (fun i => f (i+1))]; rfl
    rw [hcons, mem_insert, ih]
    constructor
    · rintro (h|⟨i,hi,hh⟩)
      · exact ⟨0,Nat.zero_lt_succ k,h⟩
      · exact ⟨i+1,by omega,hh⟩
    · rintro ⟨_|i,hi,hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨i,by omega,hh⟩

private lemma mem_cycle_word (e : Edge) (f : ℕ → ℕ) {k : ℕ} (hk : 0 < k) (h : f k = f 0) :
    e ∈ cycleEdges (word f k) ↔ ∃ i < k, e = s(f i,f (i+1)) := by
  have ht : (word f k).take 1 = [f 0] := by
    cases k with
    | zero => omega
    | succ k => rw [word_cons]; rfl
  rw [cycleEdges,ht,← h,← word_snoc,mem_path_word]

structure Segment (D : Finset Arrow) (p : Arrow → Arrow) where
  C : Finset Arrow
  start : Arrow
  stop : Arrow
  word : List ℕ
  sub : C ⊆ D
  mem_start : start ∈ C
  mem_stop : stop ∈ C
  close : stop.2 = start.1
  inside : ∀ d ∈ C, d ≠ stop → p d ∈ C ∧ p d ≠ start
  edges : C.image edgeOf = cycleEdges word
  simple : word.Nodup
  length : 3 ≤ word.length

lemma segment {D : Finset Arrow} {p : Arrow → Arrow} (hp : Circuitry D p)
    (hn : D.Nonempty) (hr : ∀ d ∈ D, d.swap ∉ D) : Nonempty (Segment D p) := by
  classical
  have hmap : Set.MapsTo p (↑D) (↑D) := fun x hx => hp.mem x hx
  let P (k : ℕ) := 0 < k ∧ ∃ a ∈ D, (p^[k] a).1 = a.1
  have ex : ∃ k, P k := by
    obtain ⟨d,hd⟩ := hn
    have hx : D.card < (range (D.card+1)).card := by simp
    obtain ⟨i,_,j,_,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hx
      (f := fun i => p^[i] d) (fun i _ => hmap.iterate i hd)
    have aux (i j : ℕ) (hij : i < j) (h : p^[i] d = p^[j] d) : ∃ k, P k := by
      refine ⟨j-i,by omega,p^[i] d,hmap.iterate i hd,?_⟩
      rw [← iterate_add_apply,Nat.sub_add_cancel hij.le,h]
    rcases lt_or_gt_of_ne hne with hh|hh
    · exact aux _ _ hh he
    · exact aux _ _ hh he.symm
  let k := Nat.find ex
  obtain ⟨hk, a, ha, hret⟩ : P k := Nat.find_spec ex
  let t (i : ℕ) := p^[i] a
  have h0 : t 0 = a := rfl
  have ht (i) : t i ∈ D := hmap.iterate i ha
  have step (i) : t (i+1) = p (t i) := iterate_succ_apply' ..
  have follow (i) : (t (i+1)).1 = (t i).2 := by rw [step]; exact hp.follow _ (ht _)
  change (t k).1 = a.1 at hret
  have hk3 : 3 ≤ k := by
    by_contra! h
    have : k = 1 ∨ k = 2 := by omega
    have h₁ := follow 0; rw [h0] at h₁
    rcases this with h|h <;> rw [h] at hret
    · have he : a.swap = a := Prod.ext (h₁.symm.trans hret) (hret.symm.trans h₁)
      exact hr a ha (he ▸ ha)
    · have he : t 1 = a.swap := Prod.ext h₁ ((follow 1).symm.trans hret)
      exact hr a ha (he ▸ ht 1)
  have short (i j : ℕ) (hij : i < j) (hj : j < k) : (t i).1 ≠ (t j).1 := by
    intro h
    apply Nat.find_min ex (show j-i < k by omega)
    refine ⟨by omega,t i,ht i,?_⟩
    change (p^[j-i] (p^[i] a)).1 = _
    rw [← iterate_add_apply,Nat.sub_add_cancel hij.le]; exact h.symm
  let C := (range k).image t
  have hC (i) (hi : i < k) : t i ∈ C := mem_image_of_mem _ (mem_range.mpr hi)
  have hkm : k-1 < k := by omega
  have hlast : k-1+1 = k := by omega
  let f (i : ℕ) := (t i).1
  refine ⟨⟨C,a,t (k-1),word f k,?_,h0 ▸ hC 0 hk,hC _ hkm,?_,?_,?_,?_,?_⟩⟩
  · intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact ht i
  · have h := follow (k-1); rw [hlast] at h; exact h.symm.trans hret
  · intro d hd hn'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have hi := mem_range.mp hi
    have hne : i ≠ k-1 := fun h => hn' (congrArg t h)
    have hb : i+1 < k := by omega
    rw [← step]
    refine ⟨hC _ hb, fun he => short 0 (i+1) (by omega) hb ?_⟩
    rw [he,h0]
  · ext e
    rw [mem_cycle_word _ _ hk hret]
    constructor
    · intro h; obtain ⟨d,hd,rfl⟩ := mem_image.mp h; obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact ⟨i,mem_range.mp hi,by simp only [f,edgeOf,follow]⟩
    · rintro ⟨i,hi,rfl⟩; exact mem_image.mpr ⟨t i,hC i hi,by simp only [f,edgeOf,follow]⟩
  · apply List.nodup_ofFn_ofInjective
    intro i j h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h'|h'|h'
    · exact (short _ _ h' j.isLt h).elim
    · exact h'
    · exact (short _ _ h' i.isLt h.symm).elim
  · simpa [word] using hk3

end EG184.BipProof
