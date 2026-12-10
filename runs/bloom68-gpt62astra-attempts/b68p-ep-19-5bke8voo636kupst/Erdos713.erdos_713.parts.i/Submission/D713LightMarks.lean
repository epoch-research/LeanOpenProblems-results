import Submission.D713HeavyMarks

/-! Right-spine tokens include the root itself, including at unused names. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open SimpleGraph Finset Function Heavy
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} (D : Deck G) {θ : ℝ}

def token (θ : ℝ) (y : V) := insert y (D.reserve true θ y)
def owners (θ : ℝ) (z : V) := univ.filter fun y ↦ z ∈ token D θ y

theorem res_size (hθ : 0 < θ) (y : V) : ((D.reserve true θ y).card:ℝ) ≤ Fintype.card Role / θ := by
  let F := D.fiber true y; let R := D.reserve true θ y
  rcases F.eq_empty_or_nonempty with h|hp
  · have emp : R = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hit : θ*F.card < (((F.filter fun f ↦ z ∈ Set.range f).card):ℝ) := (mem_filter.mp hz).2
      simp [h] at hit
    change (R.card:ℝ) ≤ _; rw [emp,card_empty,Nat.cast_zero]; positivity
  have pos := (Nat.cast_pos (α := ℝ)).mpr hp.card_pos
  let rel (z : V) (g : Tuple V) := z ∈ Set.range g
  have lo (z) (hz : z ∈ R) : θ * F.card ≤ (F.bipartiteAbove rel z).card := (mem_filter.mp hz).2.le
  have hi (g : Tuple V) (_ : g ∈ F) : ((R.bipartiteBelow rel g).card : ℝ) ≤ Fintype.card Role := by
    exact_mod_cast (card_le_card (show R.bipartiteBelow rel g ⊆ univ.image g by
      intro x hx; obtain ⟨i,rfl⟩ := (mem_filter.mp hx).2; exact mem_image_of_mem _ (mem_univ _))).trans (card_image_le.trans_eq card_univ)
  have h := card_nsmul_le_card_nsmul rel lo hi
  simp only [nsmul_eq_mul] at h
  change (R.card:ℝ) ≤ Fintype.card Role / θ
  apply (le_div_iff₀ hθ).mpr; apply le_of_mul_le_mul_right _ pos
  simpa only [mul_assoc, mul_comm (F.card:ℝ)] using h

def reservers (θ : ℝ) (z : V) := univ.filter fun a ↦ z ∈ D.reserve true θ a

theorem reserve_charge (z : V) :
    θ * ((D.books.filter (fun f ↦ f B ∈ reservers D θ z)).card:ℝ) ≤ (D.atName z).card := by
  let S := reservers D θ z
  have row a (ha : a ∈ S) : θ * ((D.books.filter (fun f ↦ f B = a)).card:ℝ) ≤
      (((D.atName z).filter (fun f ↦ f B = a)).card:ℝ) := by
    have h := (mem_filter.mp (mem_filter.mp ha).2).2.le
    have eqn : (D.fiber true a).filter (fun f ↦ z ∈ Set.range f) =
        (D.atName z).filter (fun f ↦ f B = a) := by
      ext f; simp only [Deck.atName, Deck.fiber, mem_filter]
      change (_ ∧ f B = a) ∧ z ∈ Set.range f ↔ (_ ∧ z ∈ Set.range f) ∧ f B = a
      tauto
    rw [eqn] at h; exact h
  have h := sum_le_sum row
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter D.books S (fun f ↦ f B),sum_card_fiberwise_eq_card_filter (D.atName z) S (fun f ↦ f B)] at h
  exact h.trans (Nat.cast_le.mpr (card_filter_le ..))

/-- The usual unweighted inverse reservation bound, for positive order. -/
theorem reservers_size {c C : ℝ} (reg : D.Regular c C) (hc : 0 < c) (hC : 0 ≤ C)
    (hθ : 0 < θ) (hn : 0 < Fintype.card V) (z : V) :
    ((reservers D θ z).card:ℝ) ≤ C / (c*θ) := by
  let S := reservers D θ z
  let d := Real.sqrt (Fintype.card V)
  have dp : 0 < d := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have row a (ha : a ∈ S) : c*d ≤ ((D.books.filter (fun f ↦ f B = a)).card:ℝ) := by
    have hit := (mem_filter.mp (mem_filter.mp ha).2).2
    have live : (D.fiber true a).Nonempty := by
      by_contra h; simp only [not_nonempty_iff_eq_empty.mp h,filter_empty,card_empty,Nat.cast_zero,mul_zero,lt_self_iff_false] at hit
    obtain ⟨f,hf⟩ := live
    obtain ⟨hb,he⟩ := mem_filter.mp hf
    have haRole : HasRole D B a := ⟨f,hb,he⟩
    have sub : D.atName a ⊆ D.books.filter (fun g ↦ g B = a) := by
      intro g hg; obtain ⟨hg,i,eqn⟩ := mem_filter.mp hg
      obtain rfl := role_unique D (i := i) ⟨g,hg,eqn⟩ haRole
      exact mem_filter.mpr ⟨hg,eqn⟩
    exact ((reg.2 _ ⟨f,mem_filter.mpr ⟨hb,B,he⟩⟩).1).trans (Nat.cast_le.mpr (card_le_card sub))
  have h := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter D.books S (fun f ↦ f B)] at h
  have bound := ((mul_le_mul_of_nonneg_left h hθ.le).trans (reserve_charge D z)).trans (atName_upper D hC reg z)
  apply (le_div_iff₀ (mul_pos hc hθ)).mpr
  apply le_of_mul_le_mul_right _ dp
  change θ * (S.card*(c*d)) ≤ C*d at bound
  linarith only [bound]

/-- At a large live fiber a name in a book-neighbor role cannot be reserved:
hitting that name uses the same actual edge for every occurrence. -/
theorem neighbor_off {a z : V} {i : Role} (h : HasRole D i z) (adj : (bookCount kk).Adj B i)
    (large : 1 ≤ θ * ((D.fiber true a).card:ℝ)) : z ∉ D.reserve true θ a := by
  intro hz
  let S := (D.fiber true a).filter fun f ↦ z ∈ Set.range f
  have spec {f : Tuple V} (hf : f ∈ S) : f ∈ D.books ∧ f B = a ∧ f i = z := by
    obtain ⟨hf,j,eqn⟩ := mem_filter.mp hf; obtain ⟨hb,ha⟩ := mem_filter.mp hf
    obtain rfl := role_unique D (i := j) ⟨f,hb,eqn⟩ h; exact ⟨hb,ha,eqn⟩
  have one : S.card ≤ 1 := card_le_one.mpr fun f hf g hg ↦
    D.apart _ (spec hf).1 _ (spec hg).1 _ _ adj ((spec hf).2.1.trans (spec hg).2.1.symm) ((spec hf).2.2.trans (spec hg).2.2.symm)
  have hit : θ * ((D.fiber true a).card:ℝ) < S.card := (mem_filter.mp hz).2
  exact (not_lt_of_ge (Nat.cast_le_one.mpr one)) (large.trans_lt hit)

def quota (c C θ : ℝ) : ℕ := ⌈(Fintype.card Role:ℝ)/θ⌉₊ + ⌈C/(c*θ)⌉₊ + 4

theorem token_size {c C} (hθ : 0 < θ) (y : V) : (token D θ y).card + 1 ≤ quota c C θ := by
  have le := Nat.cast_le.mp ((res_size D hθ y).trans (Nat.le_ceil _))
  have := card_insert_le y (D.reserve true θ y); unfold token quota; omega

theorem owners_size {c C} (reg : D.Regular c C) (hc : 0<c) (hC : 0<C) (hθ : 0<θ)
    (hn : 0 < Fintype.card V) (z : V) : (owners D θ z).card + 1 ≤ quota c C θ := by
  have le := Nat.cast_le.mp ((reservers_size D reg hc hC.le hθ hn z).trans (Nat.le_ceil _))
  have sub : owners D θ z ⊆ insert z (reservers D θ z) := by intro y hy; simpa [owners,token,reservers,eq_comm] using hy
  have h := (card_le_card sub).trans (card_insert_le ..); unfold quota; omega

theorem fiber_low {c C} (reg : D.Regular c C) {y} (hr : HasRole D B y) :
    c * Real.sqrt (Fintype.card V) ≤ (D.fiber true y).card := by
  obtain ⟨f,hf,ef⟩ := hr
  apply ((reg.2 _ ⟨f,mem_filter.mpr ⟨hf,B,ef⟩⟩).1).trans; apply Nat.cast_le.mpr; apply card_le_card
  intro g hg; obtain ⟨hg,i,e⟩ := mem_filter.mp hg
  obtain rfl := D.sorted _ hg _ hf i B (e.trans ef.symm); exact mem_filter.mpr ⟨hg,e⟩
end
end D713.Pack.Light
