import Submission.Algebraic.BCBudget

/-! # Balanced rooted graphs and the fresh-edge inequality for tuples of copies -/
namespace BC
open SimpleGraph Finset
noncomputable section
open Classical

abbrev Vertex (r a : ℕ) := Fin r ⊕ Fin a

def incident {r a : ℕ} (T : SimpleGraph (Vertex r a)) (S : Finset (Fin a)) :=
  T.edgeFinset.filter fun e ↦ ∃ n ∈ S, Sum.inr n ∈ e

/-- Cross-multiplied balancedness, without division or a rounding convention. -/
def Balanced {r a : ℕ} (T : SimpleGraph (Vertex r a)) (b : ℕ) : Prop :=
  ∀ S : Finset (Fin a), b*S.card ≤ a*(incident T S).card

def nonrootImages {r a : ℕ} {H : Type} [DecidableEq H] (f : Vertex r a ↪ H) :=
  univ.image fun n ↦ f (.inr n)

def verticesOf {r a : ℕ} {H : Type} [DecidableEq H] (f : Vertex r a ↪ H) := univ.image f

def edgesOf {r a : ℕ} {H : Type} [DecidableEq H] (T : SimpleGraph (Vertex r a)) (f : Vertex r a ↪ H) :=
  T.edgeFinset.image (Sym2.map f)

/-- The numerical union budget from balancedness of the *original* graph. No
conditions on overlap between different copies except agreement on roots. -/
theorem tuple_budget {r a b : ℕ} {H I : Type} [DecidableEq H] [Fintype I] (T : SimpleGraph (Vertex r a))
    (hb : Balanced T b) (f : I → Vertex r a ↪ H) (root : Fin r → H)
    (same : ∀ i k, f i (.inl k) = root k) :
    b * (univ.biUnion (fun i ↦ verticesOf (f i))).card ≤ b*r + a * (univ.biUnion (fun i ↦ edgesOf T (f i))).card := by
  let V i := nonrootImages (f i)
  let E i := edgesOf T (f i)
  have step (s : Finset I) (i : I) : b*((V i) \ s.biUnion V).card ≤ a*((E i) \ s.biUnion E).card := by
    let S := univ.filter fun n : Fin a ↦ f i (.inr n) ∉ s.biUnion V
    have hV : (V i) \ s.biUnion V = S.image (fun n ↦ f i (.inr n)) := by
      ext x
      simp [V, nonrootImages, S]
      grind
    have hVk : ((V i) \ s.biUnion V).card = S.card := by
      rw [hV]
      exact card_image_of_injective _ ((f i).injective.comp Sum.inr_injective)
    have hs : (incident T S).image (Sym2.map (f i)) ⊆ E i \ s.biUnion E := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      obtain ⟨hd',n,hn,hm⟩ := mem_filter.mp hd
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ hd',?_⟩
      intro he
      obtain ⟨j,hj,hje⟩ := mem_biUnion.mp he
      obtain ⟨d',_,heq⟩ := mem_image.mp hje
      have hmem := Sym2.mem_map.mpr (show ∃ x, x ∈ d ∧ f i x = f i (.inr n) from ⟨_,hm,rfl⟩)
      rw [← heq] at hmem
      obtain ⟨k,_,hk⟩ := Sym2.mem_map.mp hmem
      cases k with
      | inl k => rw [same, ← same i] at hk; cases (f i).injective hk
      | inr k =>
        apply (mem_filter.mp hn).2
        exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨k,mem_univ _,hk⟩⟩
    rw [hVk]
    apply (hb S).trans (Nat.mul_le_mul_left _ ?_)
    simpa [card_image_of_injective _ (Sym2.map.injective (f i).injective)] using card_le_card hs
  have h := union_budget V E (fun s i _ ↦ step s i) univ
  have hv : (univ.biUnion (fun i ↦ verticesOf (f i))) ⊆ univ.image root ∪ univ.biUnion V := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    cases k with
    | inl k => exact mem_union_left _ (mem_image.mpr ⟨k,mem_univ _, (same ..).symm⟩)
    | inr n => exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ n)⟩)
  have hv' : (univ.biUnion (fun i ↦ verticesOf (f i))).card ≤ r + (univ.biUnion V).card := by
    exact (card_le_card hv).trans ((card_union_le ..).trans (Nat.add_le_add_right (by simpa using (card_image_le (s := univ) (f := root))) _))
  exact (Nat.mul_le_mul_left b hv').trans (by simpa [Nat.mul_add,E] using Nat.add_le_add_left h (b*r))

/-- A labelled rooted power, with all the nonroot parts disjoint. -/
def slot {r a t : ℕ} (i : Fin t) : Vertex r a ↪ Vertex r (t*a) :=
  (Function.Embedding.refl _).sumMap ⟨fun n ↦ finProdFinEquiv (i,n), fun _ _ h ↦ congrArg Prod.snd (finProdFinEquiv.injective h)⟩

def power {r a : ℕ} (T : SimpleGraph (Vertex r a)) (t : ℕ) : SimpleGraph (Vertex r (t*a)) where
  Adj u v := ∃ i : Fin t, ∃ x y, T.Adj x y ∧ slot i x = u ∧ slot i y = v
  symm := ⟨fun _ _ ⟨i,x,y,h,hx,hy⟩ ↦ ⟨i,y,x,h.symm,hy,hx⟩⟩
  loopless := ⟨fun _ ⟨i,_,_,h,hx,hy⟩ ↦ h.ne ((slot i).injective (hx.trans hy.symm))⟩

theorem power_no_isolates {r a t : ℕ} (T : SimpleGraph (Vertex r a)) (ht : 0 < t)
    (hT : ∀ x, ∃ y, T.Adj x y) : ∀ u, ∃ w, (power T t).Adj u w := by
  intro u
  have h : ∃ i : Fin t, ∃ x : Vertex r a, slot i x = u := by
    cases u with
    | inl k => exact ⟨⟨0,ht⟩,.inl k,rfl⟩
    | inr k =>
      obtain ⟨⟨i,n⟩,rfl⟩ := finProdFinEquiv.surjective k
      exact ⟨i,.inr n,rfl⟩
  obtain ⟨i,x,rfl⟩ := h
  obtain ⟨y,hy⟩ := hT x
  exact ⟨slot i y,i,x,y,hy,rfl,rfl⟩

end
end BC
