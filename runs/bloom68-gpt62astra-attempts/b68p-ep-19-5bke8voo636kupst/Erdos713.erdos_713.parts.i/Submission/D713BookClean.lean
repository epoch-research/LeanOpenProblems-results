import Submission.D713BookLocal

/-! Cleaning, the edge budget, and the exceptional wedge bound. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Finset
open scoped Classical
namespace D713.BookBounds
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {v x : V} {t M : ℕ}

noncomputable def clean (G : SimpleGraph V) (M : ℕ) : SimpleGraph V where
  Adj v x := G.Adj v x ∧ ¬Rich G M v x
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hr ↦ h.2 (rich_comm.mp hr)⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem clean_le : clean G M ≤ G := fun _ _ h ↦ h.1

def CleanAt (G : SimpleGraph V) (M : ℕ) : Prop := ∀ ⦃v x⦄, G.Adj v x → ¬Rich G M v x

theorem cleanAt_clean : CleanAt (clean G M) M := by
  intro v x h hr
  apply h.2
  exact ⟨hr.1, hr.2.trans (card_le_card fun z hz ↦ mem_cn.mpr ⟨(mem_cn.mp hz).1.1, (mem_cn.mp hz).2.1⟩)⟩

theorem nbr_handshake (G : SimpleGraph V) : ∑ v, (nbr G v).card = 2*G.edgeFinset.card := by
  simpa [nbr] using G.sum_degrees_eq_twice_card_edges

theorem nbr_swap {A : Type*} [AddCommMonoid A] (G : SimpleGraph V) (f : V → V → A) :
    (∑ v, ∑ x ∈ nbr G v, f v x) = ∑ x, ∑ v ∈ nbr G x, f v x := by
  classical
  have eq (v) : nbr G v = univ.filter (G.Adj v) := by ext; simp
  simp_rw [eq, sum_filter]
  rw [sum_comm]; congr! 3 with x v; rw [adj_comm]

/-- Loss from removing edges with rich endpoints, counted locally at `v`. -/
theorem clean_loss_vertex (hM : 2*t+2 ≤ M) (hf : (Book t).Free G) (v : V) :
    M * (nbr G v).card ≤ M * (nbr (clean G M) v).card + (t-1) * (nbr G v).card := by
  classical
  let D := (nbr G v).filter (Rich G M v)
  have part : D.card + (nbr (clean G M) v).card = (nbr G v).card := by
    convert card_filter_add_card_filter_not (s := nbr G v) (Rich G M v) using 2
    congr 1; ext; simp [clean]
  have below {x} (hx : x ∈ nbr G v) : (D.bipartiteBelow G.Adj x).card ≤ t-1 := by
    have hsub : D.bipartiteBelow G.Adj x ⊆ extra G M v x := fun w hw ↦
      mem_extra.mpr ⟨(mem_filter.mp hw).2.symm, (mem_filter.mp (mem_filter.mp hw).1).2⟩
    have hle := (card_le_card hsub).trans (card_le_card (subset_union_left (s₂ := extra G M x v)))
    have := union_extra_lt hM hf (mem_nbr.mp hx)
    omega
  have loss : M * D.card ≤ (t-1) * (nbr G v).card := calc
    _ = ∑ _ ∈ D, M := by simp [Nat.mul_comm]
    _ ≤ ∑ w ∈ D, ((nbr G v).bipartiteAbove G.Adj w).card := sum_le_sum fun w hw ↦ by
      have eq : (nbr G v).bipartiteAbove G.Adj w = cn G v w := by ext; simp
      rw [eq]; exact (mem_filter.mp hw).2.2
    _ = ∑ x ∈ nbr G v, (D.bipartiteBelow G.Adj x).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _ ∈ nbr G v, (t-1) := sum_le_sum fun _ ↦ below
    _ = _ := by simp [Nat.mul_comm]
  calc _ = M * D.card + M * (nbr (clean G M) v).card := by rw [← Nat.mul_add, part]
       _ ≤ _ := by omega

theorem clean_loss (hM : 2*t+2 ≤ M) (hf : (Book t).Free G) :
    M * G.edgeFinset.card ≤ M * (clean G M).edgeFinset.card + (t-1) * G.edgeFinset.card := by
  have h := sum_le_sum (s := univ) fun v _ ↦ clean_loss_vertex hM hf v
  rw [sum_add_distrib] at h
  simp only [← mul_sum, nbr_handshake] at h
  nlinarith only [h]

noncomputable def label (G : SimpleGraph V) (M : ℕ) (v x : V) : Finset V := insert v (extra G M v x)

@[simp] theorem mem_label {w : V} : w ∈ label G M v x ↔ w = v ∨ G.Adj x w ∧ Rich G M v w := by simp [label]

theorem card_label : (label G M v x).card = (extra G M v x).card + 1 := by
  apply card_insert_of_notMem; simp [Rich]

theorem label_budget (hM : 2*t+2 ≤ M) (hf : (Book t).Free G) (hc : CleanAt G M) (h : G.Adj v x) :
    (label G M v x).card + (label G M x v).card ≤ t+1 := by
  have hd : Disjoint (extra G M v x) (extra G M x v) := by
    apply Finset.disjoint_left.mpr; intro w hw hx; exact hc (mem_extra.mp hx).1 (mem_extra.mp hw).2
  have := union_extra_lt hM hf h
  rw [card_union_of_disjoint hd] at this
  simp only [card_label]; omega

/-- Includes the diagonal, so all the remaining wedges have reciprocal codegree budget. -/
noncomputable def bad (G : SimpleGraph V) (M : ℕ) (v x : V) : Finset V :=
  (nbr G v).filter fun y ↦ y = x ∨ ∃ w ∈ cn G x y, w ≠ v ∧ ¬Rich G M v w

theorem cn_sub_labels {y : V} (hx : G.Adj v x) (hy : G.Adj v y) (hg : y ∉ bad G M v x) :
    cn G x y ⊆ label G M v x ∧ cn G x y ⊆ label G M v y := by
  have h (w) (hw : w ∈ cn G x y) : w = v ∨ Rich G M v w := by
    by_contra! hc
    exact hg (mem_filter.mpr ⟨mem_nbr.mpr hy, Or.inr ⟨w, hw, hc⟩⟩)
  constructor <;> intro w hw <;> rcases h w hw with rfl | hr
  · simp
  · exact mem_label.mpr (.inr ⟨(mem_cn.mp hw).1, hr⟩)
  · simp
  · exact mem_label.mpr (.inr ⟨(mem_cn.mp hw).2, hr⟩)

theorem bad_bound (hf : (Book t).Free G) (hx : G.Adj v x) :
    (bad G M v x).card ≤ 1 + 2*(t-1)*(M+1) := by
  classical
  obtain ⟨A,hA,hit⟩ := page_cover hf hx
  let C w := if (cn G v w).card < M then cn G v w else ∅
  have sub : bad G M v x ⊆ insert x (A ∪ A.biUnion C) := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    rcases h with rfl | ⟨w,hw,hne,hr⟩
    · simp
    have hc : (cn G v w).card < M := lt_of_not_ge (fun hm ↦ hr ⟨hne.symm, hm⟩)
    by_cases he : y = x
    · simp [he]
    obtain ⟨ha,hb⟩ := mem_cn.mp hw
    rcases hit w y ⟨ha,hb.symm,mem_nbr.mp hy,hne,he⟩ with h | h
    · apply mem_insert_of_mem; apply mem_union_right; apply mem_biUnion.mpr
      exact ⟨w,h,by simpa [C,hc] using And.intro (mem_nbr.mp hy) hb.symm⟩
    · exact mem_insert_of_mem (mem_union_left _ h)
  have hU : (A.biUnion C).card ≤ A.card * M := by
    apply card_biUnion_le_card_mul; intro w _; dsimp [C]; split_ifs with h; exact h.le; simp
  have : (A ∪ A.biUnion C).card ≤ A.card + A.card*M := (card_union_le ..).trans (Nat.add_le_add_left hU _)
  have hA' := Nat.mul_le_mul_right (M+1) hA
  have hi := card_insert_le x (A ∪ A.biUnion C)
  have hh := card_le_card sub
  nlinarith only [hh,hi,this,hA']

end D713.BookBounds
