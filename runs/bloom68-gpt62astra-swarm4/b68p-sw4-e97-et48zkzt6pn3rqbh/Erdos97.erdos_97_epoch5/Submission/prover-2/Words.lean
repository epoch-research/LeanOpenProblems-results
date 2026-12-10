import Submission.Frame

/-! # Finite full and omission words for a palette -/

namespace E97
noncomputable section
open scoped Classical

variable (A : Palette)

private def otherSlots (t : A.T) : Finset A.T := Finset.univ.erase t

private def word (s : Finset A.T) (f : A.T → Fin 4) : Multiset (A.T × A.C) :=
  s.val.map fun t => (t, A.fac t (f t))

private def colors (s : Finset A.T) (f : A.T → Fin 4) : Multiset A.C :=
  s.val.map fun t => A.fac t (f t)

/-- The base assignment fixes the quotas; they need not all be equal. -/
private def quota : Multiset A.C := colors A (otherSlots A A.hole) A.base

private abbrev FullWord :=
  {p : A.C × (A.T → Fin 4) // colors A Finset.univ p.2 = p.1 ::ₘ quota A}

/-- The value of the choice function at the omitted slot is unused. -/
private abbrev OmissionWord :=
  {q : A.T × (A.T → Fin 4) // colors A (otherSlots A q.1) q.2 = quota A}

private theorem map_all_slots {α : Type} (g : A.T → α) (t : A.T) :
    (Finset.univ : Finset A.T).val.map g = g t ::ₘ (otherSlots A t).val.map g := by
  rw [← Multiset.map_cons]
  exact congrArg (Multiset.map g) (Multiset.cons_erase (Finset.mem_univ t)).symm

private theorem word_at (f : A.T → Fin 4) (t : A.T) :
    word A Finset.univ f = (t, A.fac t (f t)) ::ₘ word A (otherSlots A t) f :=
  map_all_slots A (fun u => (u, A.fac u (f u))) t

private theorem word_update (f : A.T → Fin 4) (t : A.T) (i : Fin 4) :
    word A Finset.univ (Function.update f t i) = (t, A.fac t i) ::ₘ word A (otherSlots A t) f := by
  rw [word_at A _ t, Function.update_self]
  apply congrArg (Multiset.cons _)
  apply Multiset.map_congr rfl
  intro u hu
  have hne := (Finset.mem_erase.mp (show u ∈ (Finset.univ.erase t) from hu)).1
  simp [Function.update_of_ne hne]

private theorem word_colors (s : Finset A.T) (f : A.T → Fin 4) :
    (word A s f).map Prod.snd = colors A s f := by
  simp [word, colors, Multiset.map_map]

private theorem count_colors (s : Finset A.T) (f : A.T → Fin 4) (c : A.C) :
    (colors A s f).count c = (s.filter fun t => c = A.fac t (f t)).card :=
  Multiset.count_map _ _ _

private theorem quota_ge_three (c : A.C) : 3 ≤ (quota A).count c := by
  obtain ⟨a, ha, h⟩ := A.enough c
  rw [quota, count_colors]
  calc
    3 = (Finset.univ : Finset (Fin 3)).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn a (fun i _ => Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨(h i).1, Finset.mem_univ _⟩, (h i).2.symm⟩) ha.injOn

private theorem four_majority_slots (p : FullWord A) :
    ∃ b : Fin 4 ↪ A.T, ∀ i, A.fac (b i) (p.val.2 (b i)) = p.val.1 := by
  let s := Finset.univ.filter fun t => p.val.1 = A.fac t (p.val.2 t)
  have hs : Fintype.card (Fin 4) ≤ s.card := by
    dsimp only [s]
    rw [← count_colors A, p.property, Multiset.count_cons_self, Fintype.card_fin]
    exact Nat.succ_le_succ (quota_ge_three A _)
  obtain ⟨b, hb⟩ := Function.Embedding.exists_of_card_le_finset hs
  exact ⟨b, fun i => (Finset.mem_filter.mp (hb ⟨i, rfl⟩)).2.symm⟩

private def omitAt (p : FullWord A) (t : A.T) (ht : A.fac t (p.val.2 t) = p.val.1) :
    OmissionWord A :=
  ⟨(t, p.val.2), by
    apply (Multiset.cons_inj_right p.val.1).mp
    calc
      p.val.1 ::ₘ colors A (otherSlots A t) p.val.2 = colors A Finset.univ p.val.2 := by
        rw [← ht]
        exact (map_all_slots A (fun u => A.fac u (p.val.2 u)) t).symm
      _ = _ := p.property⟩

private def fillAt (q : OmissionWord A) (i : Fin 4) : FullWord A :=
  ⟨(A.fac q.val.1 i, Function.update q.val.2 q.val.1 i), by
    change colors A Finset.univ (Function.update q.val.2 q.val.1 i) = A.fac q.val.1 i ::ₘ quota A
    rw [← word_colors, word_update, Multiset.map_cons, word_colors, q.property]⟩

private theorem word_balance (s : Finset A.T) (f : A.T → Fin 4) :
    ((word A s f).map fun e => A.xt e.1 - A.xc e.2).sum =
      (s.val.map A.xt).sum - ((colors A s f).map A.xc).sum := by
  simp [word, colors, Multiset.map_map]

/-- The finite word frame: filling an omission chooses among four colors, and
omitting a majority occurrence chooses among at least four distinct slots. -/
noncomputable def frame (A : Palette) : Frame A := by
  refine {
    P := FullWord A
    Q := OmissionWord A
    fp := inferInstance
    fq := inferInstance
    seed := ⟨(A.hole, A.base), rfl⟩
    c := fun p => p.val.1
    t := fun q => q.val.1
    wp := fun p => word A Finset.univ p.val.2
    wq := fun q => word A (otherSlots A q.val.1) q.val.2
    D := ((Finset.univ : Finset A.T).val.map A.xt).sum - ((quota A).map A.xc).sum
    balP := fun p => ?_
    balQ := fun q => ?_
    nearP := fun p => ?_
    nearQ := fun q => ?_ }
  · rw [word_balance, p.property, Multiset.map_cons, Multiset.sum_cons]
    ring
  · have ht := congrArg Multiset.sum (map_all_slots A A.xt q.val.1)
    rw [Multiset.sum_cons] at ht
    rw [word_balance, q.property, ht]
    ring
  · obtain ⟨b, hb⟩ := four_majority_slots A p
    refine ⟨fun i => omitAt A p (b i) (hb i), b.injective, fun i => ?_⟩
    refine ⟨⟨p.val.2 (b i), hb i⟩, ?_⟩
    simpa only [omitAt, hb i] using word_at A p.val.2 (b i)
  · exact ⟨fillAt A q, (A.fac q.val.1).injective, fun i =>
      ⟨⟨i, rfl⟩, word_update A q.val.2 q.val.1 i⟩⟩

end
end E97
