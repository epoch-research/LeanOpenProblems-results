import Submission.KernelPath

/-! Lift a virtual cycle to an actual list-simple cycle. Each virtual edge owns
a distinct outside middle, and has a designated edge of the barrier colour. -/
namespace EG184.Kernel
open Finset

private def liftTail (m : Sym2 ℕ → ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y::ys => m s(x,y) :: y :: liftTail m y ys

private lemma lift_snoc (m : Sym2 ℕ → ℕ) (x : ℕ) (ys : List ℕ) (z : ℕ) :
    liftTail m x (ys ++ [z]) = liftTail m x ys ++ [m s(finish x ys,z),z] := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => simp [liftTail, finish, ih]

private lemma length_lift (m : Sym2 ℕ → ℕ) (x : ℕ) (ys : List ℕ) :
    (liftTail m x ys).length = 2*ys.length := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => simp [liftTail, ih]; omega

private lemma lift_mem {m : Sym2 ℕ → ℕ} {x z : ℕ} {ys : List ℕ} (hz : z ∈ x::liftTail m x ys) :
    z ∈ x::ys ∨ ∃ e ∈ walkE x ys, m e = z := by
  induction ys generalizing x with
  | nil => left; exact hz
  | cons y ys ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl (by simp)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr ⟨_, by rw [walk_cons]; exact mem_insert_self ..,rfl⟩
    rcases ih hz with h | ⟨e,he,hm⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr ⟨e, by rw [walk_cons]; exact mem_insert_of_mem he,hm⟩

private lemma lift_nodup {Q : ES} {P : Block} {m : Sym2 ℕ → ℕ}
    (hinj : Set.InjOn m Q) (hout : ∀ e ∈ Q, m e ∉ P)
    {x : ℕ} {ys : List ℕ} (hn : (x::ys).Nodup) (hv : (x::ys).toFinset ⊆ P) (hQ : walkE x ys ⊆ Q) :
    (x::liftTail m x ys).Nodup := by
  induction ys generalizing x with
  | nil => simp [liftTail]
  | cons y ys ih =>
    rw [walk_cons,insert_subset_iff] at hQ
    have hv' : (y::ys).toFinset ⊆ P := (by simp : (y::ys).toFinset ⊆ (x::y::ys).toFinset).trans hv
    have hx := hv (by simp : x ∈ (x::y::ys).toFinset)
    have hx' : x ≠ m s(x,y) := fun eq => hout _ hQ.1 (eq ▸ hx)
    have hmx : m s(x,y) ∉ y::liftTail m y ys := by
      intro h; rcases lift_mem h with h | ⟨e,he,hme⟩
      · exact hout _ hQ.1 (hv' (List.mem_toFinset.mpr h))
      · exact walk_fresh hn.notMem ((hinj (hQ.2 he) hQ.1 hme) ▸ he)
    have hx'' : x ∉ y::liftTail m y ys := by
      intro h; rcases lift_mem h with h | ⟨e,he,hme⟩
      · exact hn.notMem h
      · exact hout _ (hQ.2 he) (hme ▸ hx)
    exact List.nodup_cons.mpr ⟨by simpa [liftTail,List.mem_cons] using And.intro hx' hx'',
      List.nodup_cons.mpr ⟨hmx,ih hn.tail hv' hQ.2⟩⟩

private theorem lift_edges {Q E D : ES} {m : Sym2 ℕ → ℕ} {ticket : Sym2 ℕ → Sym2 ℕ}
    (hedge : ∀ a b, s(a,b) ∈ Q →
      s(a,m s(a,b)) ∈ E ∧ s(m s(a,b),b) ∈ E ∧ ticket s(a,b) ∈ D ∧
      (ticket s(a,b) = s(a,m s(a,b)) ∨ ticket s(a,b) = s(m s(a,b),b)))
    {x : ℕ} {ys : List ℕ} (hQ : walkE x ys ⊆ Q) :
    walkE x (liftTail m x ys) ⊆ E ∧ (walkE x ys).image ticket ⊆ walkE x (liftTail m x ys) ∩ D := by
  induction ys generalizing x with
  | nil => simp [liftTail]
  | cons y ys ih =>
    rw [walk_cons,insert_subset_iff] at hQ
    obtain ⟨ha,hb,hD,ht⟩ := hedge _ _ hQ.1
    obtain ⟨hE,hI⟩ := ih hQ.2
    simp only [liftTail, walk_cons, insert_subset_iff, image_insert]
    refine ⟨⟨ha,hb,hE⟩,⟨mem_inter.mpr ⟨?_,hD⟩,?_⟩⟩
    · rcases ht with h | h <;> simp [h]
    · intro e he; obtain ⟨h,h'⟩ := mem_inter.mp (hI he)
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem h),h'⟩

/-- One-subdivision transfers the coloured circumference bound to the core. -/
theorem short_of_subdivision {Q E D : ES} {P : Block} {m : Sym2 ℕ → ℕ} {ticket : Sym2 ℕ → Sym2 ℕ}
    {L : ℕ} (hinj : Set.InjOn m Q) (hout : ∀ e ∈ Q, m e ∉ P) (hV : verts Q ⊆ P)
    (htinj : Set.InjOn ticket Q)
    (hedge : ∀ a b, s(a,b) ∈ Q →
      s(a,m s(a,b)) ∈ E ∧ s(m s(a,b),b) ∈ E ∧ ticket s(a,b) ∈ D ∧
      (ticket s(a,b) = s(a,m s(a,b)) ∨ ticket s(a,b) = s(m s(a,b),b)))
    (hclean : ∀ C ⊆ E, Circ C → (C ∩ D).card ≤ L)
    (x : ℕ) (ys : List ℕ) (hn : (x::ys).Nodup) (hl : 2 ≤ ys.length)
    (hQ : walkE x (ys ++ [x]) ⊆ Q) : ys.length + 1 ≤ L := by
  let z := m s(finish x ys,x)
  have hQs := hQ; rw [walk_snoc,insert_subset_iff] at hQs
  have hv : (x::ys).toFinset ⊆ P := by
    intro v hv
    -- The list from x back to x is a nonempty traversal. Every core vertex is incident.
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl | hm
      · exact hV (left_v (b := y) (hQs.2 (by simp)))
      ·
        have hvisit : ∀ a (l : List ℕ), walkE a l ⊆ Q → ∀ b ∈ l, b ∈ verts Q := by
          intro a l; induction l generalizing a with
          | nil => simp
          | cons y t ih =>
            rw [walk_cons,insert_subset_iff]; intro h b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact right_v h.1
            · exact ih _ h.2 b hb
        exact hV (hvisit _ _ hQs.2 _ hm)
  have hlift := lift_nodup hinj hout hn hv hQs.2
  have hfresh : z ∉ x::liftTail m x ys := by
    intro h; rcases lift_mem h with h | ⟨e,he,hm⟩
    · exact hout _ hQs.1 (hv (List.mem_toFinset.mpr h))
    · exact closing_fresh hn hl ((hinj (hQs.2 he) hQs.1 hm) ▸ he)
  obtain ⟨hE,hI⟩ := lift_edges hedge hQ
  have hC : Circ (walkE x (liftTail m x (ys ++ [x]))) := by
    refine ⟨x, liftTail m x ys ++ [z], ?_, ?_, ?_⟩
    · change ((x::liftTail m x ys) ++ [z]).Nodup; exact List.nodup_append.mpr ⟨hlift,by simp, fun a ha b hb => by
        obtain rfl : b = z := by simpa using hb
        exact fun eq => hfresh (eq ▸ ha)⟩
    · simp [length_lift]; omega
    · change walkE x _ = walkE x _; rw [lift_snoc, List.append_assoc]; rfl
  have hbound := (card_le_card hI).trans (hclean _ hE hC)
  rw [card_image_of_injOn (htinj.mono hQ)] at hbound
  rwa [walk_snoc,card_insert_of_notMem (closing_fresh hn hl),walk_card hn] at hbound

end EG184.Kernel
