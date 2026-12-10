import Submission.HTPatchDefs713

/-! Finite block packing on one common set of actual labels. At each insertion
we may forbid the conflict neighborhoods of even the as-yet unused values of
the previous total function: the cost is at most `card A * c` in all. -/
open Finset
open scoped Classical
namespace HTTrain713.Plant

abbrev SepOn {A V : Type*} (C : V → V → Prop) (s : Set A) (f : A → V) :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ≠ b → ¬ C (f a) (f b)

variable {A V I D : Type*} [Fintype A] [Fintype V] [Fintype I]

/-- Insert a finite family of private blocks, retaining an already fixed part of a map. -/
theorem pack_blocks {C : V → V → Prop} {c t : ℕ}
    (hsym : ∀ ⦃x y⦄, C x y → C y x) (hdeg : ∀ x, (univ.filter (C x)).card ≤ c)
    (ht : Fintype.card A * c ≤ t) (old new : Set A) (f : A → V) (hf : SepOn C old f)
    (key : I × D → A) (hinj : Function.Injective key)
    (hnot : ∀ i d, key (i,d) ∉ old) (hcov : ∀ a ∈ new, a ∈ old ∨ ∃ i d, key (i,d) = a)
    (P : I → (D → V) → Prop)
    (get : ∀ i (B : Finset V), B.card ≤ t → ∃ u : D → V, P i u ∧
      (∀ d, u d ∉ B) ∧ Pairwise (fun d e => ¬ C (u d) (u e))) :
    ∃ g : A → V, (∀ a ∈ old, g a = f a) ∧ (∀ i, P i (fun d => g (key (i,d)))) ∧
      SepOn C new g := by
  classical
  let dom (s : Finset I) : Set A := {a | a ∈ old ∨ ∃ i ∈ s, ∃ d, key (i,d) = a}
  have grow (s : Finset I) : ∃ g : A → V, (∀ a ∈ old, g a = f a) ∧
      (∀ i ∈ s, P i (fun d => g (key (i,d)))) ∧ SepOn C (dom s) g := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨f, by simp, by simp, ?_⟩
      simpa [dom] using hf
    | @insert j s hj ih =>
      obtain ⟨g,hold,hP,hsep⟩ := ih
      let B := univ.biUnion fun a => univ.filter (C (g a))
      have hB : B.card ≤ t := calc
        _ ≤ ∑ a, (univ.filter (C (g a))).card := card_biUnion_le
        _ ≤ ∑ _ : A, c := sum_le_sum fun a _ => hdeg (g a)
        _ = _ := by simp
        _ ≤ t := ht
      obtain ⟨u,hu,avoid,inside⟩ := get j B hB
      have cross (a : A) (d : D) : ¬ C (g a) (u d) := fun h =>
        avoid d (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
      let k (d : D) := key (j,d)
      have hk : Function.Injective k := fun _ _ he => congrArg Prod.snd (hinj he)
      let g' := Function.extend k u g
      have fresh (d) : g' (k d) = u d := hk.extend_apply u g d
      have kept (a) (ha : a ∈ dom s) : g' a = g a := by
        apply Function.extend_apply'
        rintro ⟨d,rfl⟩
        rcases ha with h | ⟨i,hi,e,he⟩
        · exact hnot j d h
        · have he' : i = j := congrArg Prod.fst (hinj he)
          exact hj (he' ▸ hi)
      have split (a) (ha : a ∈ dom (insert j s)) : a ∈ dom s ∨ ∃ d, k d = a := by
        rcases ha with h | ⟨i,hi,d,rfl⟩
        · exact Or.inl (Or.inl h)
        · rcases mem_insert.mp hi with rfl | hi
          · exact Or.inr ⟨d,rfl⟩
          · exact Or.inl (Or.inr ⟨i,hi,d,rfl⟩)
      refine ⟨g',fun a ha => (kept a (Or.inl ha)).trans (hold a ha), ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact (funext fresh) ▸ hu
        · have he : (fun d => g' (key (i,d))) = fun d => g (key (i,d)) :=
            funext fun d => kept _ (Or.inr ⟨i,hi,d,rfl⟩)
          rw [he]; exact hP i hi
      · intro a ha b hb hab
        rcases split a ha with ha | ⟨d,rfl⟩ <;> rcases split b hb with hb | ⟨e,rfl⟩
        · rw [kept _ ha, kept _ hb]; exact hsep ha hb hab
        · rw [kept _ ha, fresh]; exact cross _ _
        · rw [fresh, kept _ hb]; exact fun h => cross _ _ (hsym h)
        · rw [fresh, fresh]; exact inside (fun he => hab (congrArg k he))
  obtain ⟨g,h₀,h₁,h₂⟩ := grow univ
  have incl (a) (ha : a ∈ new) : a ∈ dom univ := by
    rcases hcov a ha with h|⟨i,d,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,mem_univ _,d,rfl⟩
  exact ⟨g,h₀,fun i => h₁ i (mem_univ _),fun ⦃a⦄ ha ⦃b⦄ hb h => h₂ (incl a ha) (incl b hb) h⟩

/-- One-label specialization: any feasible unary predicate can be maintained. -/
theorem pack_points {C : V → V → Prop} {c t : ℕ}
    (hsym : ∀ ⦃x y⦄, C x y → C y x) (hdeg : ∀ x, (univ.filter (C x)).card ≤ c)
    (ht : Fintype.card A * c ≤ t) (old new : Set A) (f : A → V) (hf : SepOn C old f)
    (key : I → A) (hinj : Function.Injective key)
    (hnot : ∀ i, key i ∉ old) (hcov : ∀ a ∈ new, a ∈ old ∨ ∃ i, key i = a)
    (P : I → V → Prop) (get : ∀ i (B : Finset V), B.card ≤ t → ∃ x, P i x ∧ x ∉ B) :
    ∃ g : A → V, (∀ a ∈ old, g a = f a) ∧ (∀ i, P i (g (key i))) ∧ SepOn C new g := by
  apply pack_blocks (D := Unit) hsym hdeg ht old new f hf (fun p => key p.1)
    (fun x y he => Prod.ext (hinj he) (Subsingleton.elim _ _)) (fun i _ => hnot i)
    (fun a ha => (hcov a ha).imp_right fun ⟨i,hi⟩ => ⟨i,(),hi⟩) (fun i u => P i (u ()))
  intro i B hB
  obtain ⟨x,hx,hn⟩ := get i B hB
  exact ⟨fun _ => x,hx,fun _ => hn,fun ⦃_ _⦄ h => False.elim (h (Subsingleton.elim _ _))⟩

end HTTrain713.Plant
