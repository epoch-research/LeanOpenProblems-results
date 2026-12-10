import Submission.D713DeckDefs

/-! Incidence bounds for marks of repeated opposite pairs. Multiplicity is counted
in *books*, so even the whole mass blocked by a fixed name admits a uniform bound. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Heavy
open SimpleGraph Finset Function
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} (D : Deck G) {θ : ℝ}

abbrev Tuple (V : Type) := Role → V

def HasRole (i : Role) (x : V) : Prop := ∃ f ∈ D.books, f i = x

omit [Fintype V] in
theorem role_unique {i j x} (h : HasRole D i x) (h' : HasRole D j x) : i = j := by
  obtain ⟨f,hf,e⟩ := h; obtain ⟨g,hg,e'⟩ := h'; exact D.sorted _ hf _ hg _ _ (e.trans e'.symm)

theorem spine : (bookCount kk).Adj A B := book_flag.mpr (Or.inl rfl)
theorem lastEdge : (bookCount kk).Adj V₁ B := book_flag.mpr (Or.inr (Or.inl rfl))

def batch (f : Tuple V) := D.books.filter fun g ↦ g A = f A ∧ g V₁ = f V₁

def mark (θ : ℝ) (f : Tuple V) := insert (f A) (insert (f V₁) (D.reserve false θ (f A)))

theorem mark_a (f : Tuple V) : f A ∈ mark D θ f := mem_insert_self ..
theorem mark_v (f : Tuple V) : f V₁ ∈ mark D θ f := mem_insert_of_mem (mem_insert_self ..)
theorem mark_res (f : Tuple V) : D.reserve false θ (f A) ⊆ mark D θ f :=
  fun _ h ↦ mem_insert_of_mem (mem_insert_of_mem h)

def width (θ : ℝ) : ℝ := Fintype.card Role / θ + 2

theorem mark_size (hθ : 0 < θ) {f : Tuple V} (hf : f ∈ D.books) :
    ((mark D θ f).card : ℝ) ≤ width θ := by
  let F := D.fiber false (f A); let R := D.reserve false θ (f A)
  have pos : (0:ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,rfl⟩⟩)
  let rel (z : V) (g : Tuple V) := z ∈ Set.range g
  have lo (z) (hz : z ∈ R) : θ * F.card ≤ (F.bipartiteAbove rel z).card := (mem_filter.mp hz).2.le
  have hi (g : Tuple V) (_ : g ∈ F) : ((R.bipartiteBelow rel g).card : ℝ) ≤ Fintype.card Role := by
    exact_mod_cast (card_le_card (show R.bipartiteBelow rel g ⊆ univ.image g by
      intro x hx; obtain ⟨i,rfl⟩ := (mem_filter.mp hx).2; exact mem_image_of_mem _ (mem_univ _))).trans (card_image_le.trans_eq card_univ)
  have h := card_nsmul_le_card_nsmul rel lo hi
  simp only [nsmul_eq_mul] at h
  have hR : (R.card:ℝ) ≤ Fintype.card Role / θ := by
    apply (le_div_iff₀ hθ).mpr; apply le_of_mul_le_mul_right _ pos
    simpa only [mul_assoc, mul_comm (F.card:ℝ)] using h
  have adds : (mark D θ f).card ≤ R.card + 2 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_insert_le ..))
  unfold width; exact (show ((mark D θ f).card:ℝ) ≤ R.card+2 by exact_mod_cast adds).trans (by linarith only [hR])

/-- Books in fibers reserving `z`, charged at rate `θ` to occurrences of `z`.
This is the weighted version of bounded inverse multiplicity. -/
def reservers (θ : ℝ) (z : V) := univ.filter fun a ↦ z ∈ D.reserve false θ a

theorem reserve_charge (z : V) :
    θ * ((D.books.filter (fun f ↦ f A ∈ reservers D θ z)).card:ℝ) ≤ (D.atName z).card := by
  let S := reservers D θ z
  have row a (ha : a ∈ S) : θ * ((D.books.filter (fun f ↦ f A = a)).card:ℝ) ≤
      (((D.atName z).filter (fun f ↦ f A = a)).card:ℝ) := by
    have h := (mem_filter.mp (mem_filter.mp ha).2).2.le
    have eqn : (D.fiber false a).filter (fun f ↦ z ∈ Set.range f) =
        (D.atName z).filter (fun f ↦ f A = a) := by
      ext f; simp only [Deck.atName, Deck.fiber, mem_filter]
      change (_ ∧ f A = a) ∧ z ∈ Set.range f ↔ (_ ∧ z ∈ Set.range f) ∧ f A = a
      tauto
    rw [eqn] at h; exact h
  have h := sum_le_sum row
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter D.books S (fun f ↦ f A),sum_card_fiberwise_eq_card_filter (D.atName z) S (fun f ↦ f A)] at h
  exact h.trans (Nat.cast_le.mpr (card_filter_le ..))

theorem atName_upper {c C : ℝ} (hC : 0 ≤ C) (reg : D.Regular c C) (z : V) :
    ((D.atName z).card:ℝ) ≤ C * Real.sqrt (Fintype.card V) := by
  by_cases h : (D.atName z).Nonempty
  · exact (reg.2 _ h).2
  · simp only [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]; positivity

/-- The usual unweighted inverse reservation bound, for positive order. -/
theorem reservers_size {c C : ℝ} (reg : D.Regular c C) (hc : 0 < c) (hC : 0 ≤ C)
    (hθ : 0 < θ) (hn : 0 < Fintype.card V) (z : V) :
    ((reservers D θ z).card:ℝ) ≤ C / (c*θ) := by
  let S := reservers D θ z
  let d := Real.sqrt (Fintype.card V)
  have dp : 0 < d := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have row a (ha : a ∈ S) : c*d ≤ ((D.books.filter (fun f ↦ f A = a)).card:ℝ) := by
    have hit := (mem_filter.mp (mem_filter.mp ha).2).2
    have live : (D.fiber false a).Nonempty := by
      by_contra h; simp only [not_nonempty_iff_eq_empty.mp h,filter_empty,card_empty,Nat.cast_zero,mul_zero,lt_self_iff_false] at hit
    obtain ⟨f,hf⟩ := live
    obtain ⟨hb,he⟩ := mem_filter.mp hf
    have haRole : HasRole D A a := ⟨f,hb,he⟩
    have sub : D.atName a ⊆ D.books.filter (fun g ↦ g A = a) := by
      intro g hg; obtain ⟨hg,i,eqn⟩ := mem_filter.mp hg
      obtain rfl := role_unique D (i := i) ⟨g,hg,eqn⟩ haRole
      exact mem_filter.mpr ⟨hg,eqn⟩
    exact ((reg.2 _ ⟨f,mem_filter.mpr ⟨hb,A,he⟩⟩).1).trans (Nat.cast_le.mpr (card_le_card sub))
  have h := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter D.books S (fun f ↦ f A)] at h
  have bound := ((mul_le_mul_of_nonneg_left h hθ.le).trans (reserve_charge D z)).trans (atName_upper D hC reg z)
  apply (le_div_iff₀ (mul_pos hc hθ)).mpr
  apply le_of_mul_le_mul_right _ dp
  change θ * (S.card*(c*d)) ≤ C*d at bound
  linarith only [bound]

/-- Mass of *all* books whose pair mark contains a specified name. -/
theorem mark_load (hθ : 0 < θ) (z : V) :
    ((D.books.filter (fun f ↦ z ∈ mark D θ f)).card:ℝ) ≤ (1 + 1/θ) * (D.atName z).card := by
  let P := D.books.filter fun f ↦ f A ∈ reservers D θ z
  have sub : D.books.filter (fun f ↦ z ∈ mark D θ f) ⊆ D.atName z ∪ P := by
    intro f hf; obtain ⟨hb,hm⟩ := mem_filter.mp hf
    rcases mem_insert.mp hm with e|hm
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,A,e.symm⟩)
    rcases mem_insert.mp hm with e|hm
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,V₁,e.symm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hb,mem_filter.mpr ⟨mem_univ _,hm⟩⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  have hp : (P.card:ℝ) ≤ (D.atName z).card / θ := (le_div_iff₀ hθ).mpr (by rw [mul_comm]; exact reserve_charge D z)
  calc _ ≤ ((D.atName z).card:ℝ) + P.card := by exact_mod_cast h
       _ ≤ _ := by rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]; linarith only [hp]

/-- At a large live fiber a name in a book-neighbor role cannot be reserved:
hitting that name uses the same actual edge for every occurrence. -/
theorem neighbor_off {a z : V} {i : Role} (h : HasRole D i z) (adj : (bookCount kk).Adj A i)
    (large : 1 ≤ θ * ((D.fiber false a).card:ℝ)) : z ∉ D.reserve false θ a := by
  intro hz
  let S := (D.fiber false a).filter fun f ↦ z ∈ Set.range f
  have spec {f : Tuple V} (hf : f ∈ S) : f ∈ D.books ∧ f A = a ∧ f i = z := by
    obtain ⟨hf,j,eqn⟩ := mem_filter.mp hf; obtain ⟨hb,ha⟩ := mem_filter.mp hf
    obtain rfl := role_unique D (i := j) ⟨f,hb,eqn⟩ h; exact ⟨hb,ha,eqn⟩
  have one : S.card ≤ 1 := card_le_one.mpr fun f hf g hg ↦
    D.apart _ (spec hf).1 _ (spec hg).1 _ _ adj ((spec hf).2.1.trans (spec hg).2.1.symm) ((spec hf).2.2.trans (spec hg).2.2.symm)
  have hit : θ * ((D.fiber false a).card:ℝ) < S.card := (mem_filter.mp hz).2
  exact (not_lt_of_ge (Nat.cast_le_one.mpr one)) (large.trans_lt hit)

end
end D713.Pack.Heavy
