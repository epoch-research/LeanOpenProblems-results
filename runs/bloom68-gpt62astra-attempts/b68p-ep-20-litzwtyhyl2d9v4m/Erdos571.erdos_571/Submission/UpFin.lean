import Submission.RegularSpec

/-! Finitary selection and fiber-counting tools for the two-apex argument. -/
namespace E571.Up
noncomputable section
open Finset Function
open scoped Classical
variable {α β ι : Type*}

def fib (s : Finset α) (f : α → β) (b : β) : Finset α := s.filter (fun a => f a = b)
@[simp] theorem mem_fib {s : Finset α} {f : α → β} {a : α} {b : β} :
    a ∈ fib s f b ↔ a ∈ s ∧ f a = b := by simp [fib]

theorem fib_mono {s t : Finset α} (hst : s ⊆ t) (f : α → β) (b : β) :
    fib s f b ⊆ fib t f b := filter_subset_filter _ hst

theorem fibers_le {s : Finset α} {t : Finset β} {f : α → β} {B : ℕ}
    (hm : ∀ a ∈ s, f a ∈ t) (hf : ∀ b ∈ t, (fib s f b).card ≤ B) :
    s.card ≤ t.card * B := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) hm]
  exact sum_le_card_nsmul _ _ _ hf

theorem fibers_ge {s : Finset α} {t : Finset β} {f : α → β} {B : ℕ}
    (hf : ∀ b ∈ t, B ≤ (fib s f b).card) : t.card * B ≤ s.card := by
  calc t.card * B = ∑ _ ∈ t, B := by simp
       _ ≤ ∑ b ∈ t, (fib s f b).card := sum_le_sum hf
       _ = (s.filter (fun a => f a ∈ t)).card := sum_card_fiberwise_eq_card_filter _ _ _
       _ ≤ _ := card_filter_le _ _

theorem largest_fiber {s : Finset α} {t : Finset β} {f : α → β}
    (hm : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty) :
    ∃ b ∈ t, s.card ≤ t.card * (fib s f b).card := by
  obtain ⟨b,hb,h⟩ := t.exists_max_image (fun b => (fib s f b).card) ht
  exact ⟨b,hb,fibers_le hm h⟩

theorem cover_le {s : Finset α} {t : Finset ι} {F : ι → Finset α} {B : ℕ}
    (h : ∀ a ∈ s, ∃ i ∈ t, a ∈ F i) (hF : ∀ i ∈ t, (F i).card ≤ B) :
    s.card ≤ t.card * B := by
  refine (card_le_card (t := t.biUnion F) (fun a ha => mem_biUnion.mpr (h a ha))).trans ?_
  exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hF)

/-- Greedy packing. A selected object costs at most `B` objects including itself. -/
theorem pack {s : Finset α} {R : α → α → Prop} {B : ℕ}
    (hrefl : ∀ a ∈ s, R a a) (hsymm : ∀ a ∈ s, ∀ b ∈ s, R a b → R b a)
    (hB : ∀ a ∈ s, (s.filter (R a)).card ≤ B) :
    ∃ t ⊆ s, s.card ≤ t.card * B ∧ ∀ a ∈ t, ∀ b ∈ t, R a b → a = b := by
  classical
  induction n : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases s.eq_empty_or_nonempty with hs|⟨a,ha⟩
    · subst s; rw [← n]; exact ⟨∅,by simp,by simp,by simp⟩
    let u := s.filter (R a)
    let v := s \ u
    have hu : u ⊆ s := filter_subset ..
    have hv : v ⊆ s := sdiff_subset
    have hsum : v.card + u.card = s.card := card_sdiff_add_card_eq_card hu
    have hau : a ∈ u := mem_filter.mpr ⟨ha,hrefl a ha⟩
    have hpos := card_pos.mpr ⟨a,hau⟩
    obtain ⟨t,ht,hsize,hsep⟩ := ih v.card (by omega) (s := v)
      (fun b hb => hrefl b (hv hb)) (fun b hb c hc => hsymm b (hv hb) c (hv hc))
      (fun b hb => (card_le_card (filter_subset_filter _ hv)).trans (hB b (hv hb))) rfl
    have hnot (b) (hb : b ∈ t) : ¬ R a b := by
      intro hh; exact (mem_sdiff.mp (ht hb)).2 (mem_filter.mpr ⟨hv (ht hb),hh⟩)
    refine ⟨insert a t,insert_subset ha (ht.trans hv),?_,?_⟩
    · rw [card_insert_of_notMem (fun hh => hnot a hh (hrefl a ha)),Nat.add_mul,one_mul]
      have := hB a ha; change u.card ≤ B at this; omega
    · intro b hb c hc hh
      rcases mem_insert.mp hb with h|hb
      · subst b; rcases mem_insert.mp hc with h|hc
        · exact h.symm
        · exact (hnot _ hc hh).elim
      · rcases mem_insert.mp hc with h|hc
        · subst c; exact (hnot _ hb (hsymm _ (hv (ht hb)) _ ha hh)).elim
        · exact hsep _ hb _ hc hh

/-- Color coding by counting extensions of a prescription on an injective tuple. -/
theorem colors_prescribed [Fintype α] [Fintype β] [Fintype ι]
    (p : ι → α) (hp : Injective p) (g : ι → β) :
    ((univ : Finset (α → β)).filter (fun c => ∀ i, c (p i) = g i)).card =
      Fintype.card β ^ (Fintype.card α - Fintype.card ι) := by
  let u := univ.image p
  let z (a : α) : Finset β := if h : ∃ i, p i = a then {g h.choose} else univ
  have hz : (univ.filter (fun c : α → β => ∀ i, c (p i) = g i)) = Fintype.piFinset z := by
    ext c
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h a; dsimp [z]; split_ifs with he
      · exact mem_singleton.mpr ((congrArg c he.choose_spec.symm).trans (h he.choose))
      · simp
    · intro h i; specialize h (p i)
      let he : ∃ j, p j = p i := ⟨i,rfl⟩
      simpa [z,dif_pos he,hp he.choose_spec] using h
  rw [hz,Fintype.card_piFinset,← prod_filter_mul_prod_filter_not univ (· ∈ u)]
  have hyes (a) (ha : a ∈ u) : (z a).card = 1 := by
    rcases mem_image.mp ha with ⟨i,_,hi⟩; simp [z, dif_pos (show ∃ i, p i = a from ⟨i,hi⟩)]
  have hno (a) (ha : a ∉ u) : (z a).card = Fintype.card β := by
    have he : ¬ ∃ i, p i = a := by rintro ⟨i,rfl⟩; exact ha (mem_image_of_mem p (mem_univ _))
    simp [z,he]
  simp only [filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff]
  rw [prod_congr rfl hyes,prod_congr rfl (fun a ha => hno a (mem_sdiff.mp ha).2)]
  simp [u,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hp]

theorem color_family [Fintype α] [Fintype β] [Nonempty β] [Fintype ι]
    (s : Finset (ι → α)) (hs : ∀ p ∈ s, Injective p) (g : ι → β) :
    ∃ c : α → β, s.card ≤ (Fintype.card β ^ Fintype.card ι) *
      (s.filter (fun p => ∀ i, c (p i) = g i)).card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · exact ⟨fun _ => Classical.arbitrary _,by simp⟩
  have hle := Fintype.card_le_of_injective p (hs p hp)
  let T := Fintype.card β ^ (Fintype.card α - Fintype.card ι)
  obtain ⟨c,_,hc⟩ := univ.exists_max_image
    (fun (c : α → β) => (s.filter (fun p => ∀ i, c (p i) = g i)).card) univ_nonempty
  refine ⟨c,Nat.le_of_mul_le_mul_right (c := T) ?_ (pow_pos Fintype.card_pos _)⟩
  calc s.card * T = ∑ p ∈ s, ((univ : Finset (α → β)).filter (fun c => ∀ i, c (p i) = g i)).card := by
         rw [← sum_const_nat (m := T) (fun p hp => colors_prescribed p (hs p hp) g)]
       _ = ∑ c : α → β, (s.filter (fun p => ∀ i, c (p i) = g i)).card := by
         simp only [card_filter]; rw [sum_comm]
       _ ≤ Fintype.card (α → β) * _ := sum_le_card_nsmul _ _ _ hc
       _ = _ := by rw [Fintype.card_fun]; nth_rw 1 [show Fintype.card α = Fintype.card ι + (Fintype.card α - Fintype.card ι) by omega]; rw [pow_add]; dsimp [T]; ring
end
end E571.Up
