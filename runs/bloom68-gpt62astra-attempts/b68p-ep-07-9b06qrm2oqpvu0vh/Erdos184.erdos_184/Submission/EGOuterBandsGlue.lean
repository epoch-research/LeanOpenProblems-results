import Submission.EGOuterBase

/-! # Accounting for consecutive degree batches

The two base batches are disjoint, but the second one acts on the *residual*
spokes of the first. `reserve_after` retains the original-degree floor, plus
the degrees of both the residual first batch and the untouched second batch.
-/
namespace EG.Outer.Bands
open Thin Finset
variable {V : Type*} [DecidableEq V]

abbrev Reserve (S B : Finset V) (h : V → ℕ) (E J : Edges V) :=
  ∀ v ∈ S, h v + (nbr E S v).card ≤ (nbr J B v).card

theorem reserve_sub {S B : Finset V} {h : V → ℕ} {E J F : Edges V}
    (r : Reserve S B h E J) (hf : F ⊆ E) : Reserve S B h F J := fun v hv ↦
  (Nat.add_le_add_left (card_le_card (nbr_mono hf Subset.rfl v)) _).trans (r v hv)

theorem reserve_restrict {S B C : Finset V} {h : V → ℕ} {E J F : Edges V} {d : ℕ}
    (r : Reserve S B h E J) (hf : F ⊆ E) (hc : C ⊆ S) (hd : ∀ v ∈ C, d ≤ h v) :
    ∀ v ∈ C, d + (nbr F S v).card ≤ (nbr J B v).card := fun v hv ↦
  (Nat.add_le_add (hd v hv) (card_le_card (nbr_mono hf Subset.rfl v))).trans (r v (hc hv))

private theorem degree_union {P Q : Edges V} (d : Disjoint P Q) (Z : Finset V) (v : V) :
    (nbr (P∪Q) Z v).card = (nbr P Z v).card + (nbr Q Z v).card := by
  have eqn : nbr (P∪Q) Z v = nbr P Z v ∪ nbr Q Z v := by ext; simp only [mem_nbr,mem_union]; tauto
  rw [eqn, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hp hq ↦ disjoint_left.mp d (mem_nbr.mp hp).2 (mem_nbr.mp hq).2

private theorem degree_diff {E A : Edges V} (ha : A ⊆ E) (Z : Finset V) (v : V) :
    (nbr (E\A) Z v).card + (nbr A Z v).card = (nbr E Z v).card := by
  rw [nbr_sub,card_sdiff_add_card_eq_card (nbr_mono ha Subset.rfl v)]

theorem reserve_after {S B : Finset V} {h : V → ℕ} {P Q J R L : Edges V} (d : Disjoint P Q)
    (r : Reserve S B h (P∪Q) J) (hr : R ⊆ P) (hl : L ⊆ J)
    (paid : ∀ v ∈ S, (nbr (J\L) B v).card ≤ (nbr (P\R) S v).card) :
    Reserve S B h (R∪Q) L := by
  intro v hv
  have floor := r v hv; rw [degree_union d] at floor
  rw [degree_union (d.mono_left hr)]
  have := degree_diff hr S v; have := degree_diff hl B v; have := paid v hv
  omega

omit [DecidableEq V] in
theorem base_spokes_disj {S B : Finset V} {H J : Edges V} (hd : Disjoint S B) (hH : On H S) (hJ : Across J S B) :
    Disjoint H J := by
  apply disjoint_left.mpr; intro e; induction e using Sym2.inductionOn with | _ x y =>
    intro he hj; obtain ⟨hx,hy,_⟩ := hH _ _ he
    rcases hJ _ _ hj with h|h
    · exact disjoint_left.mp hd hy h.2
    · exact disjoint_left.mp hd hx h.1

/-- Add the base batches and their costs, but thread the spoke supply. All
charges in the output again count actual edges spent at the given vertex. -/
theorem sequential {S B : Finset V} {h : V → ℕ} {P Q J : Edges V} {k m n a b c e : ℕ}
    (d : Disjoint P Q) (dj : Disjoint (P∪Q) J) (r : Reserve S B h (P∪Q) J)
    (first : Clean S B P J k m a c)
    (later : ∀ L ⊆ J, Reserve S B h Q L → Clean S B Q L k n b e) :
    Clean S B (P∪Q) J k (m+n) (a+b) (c+e) := by
  obtain ⟨R,hr,L,hl,T,ht,wt,rem,pk,paid⟩ := first
  have r' := reserve_after d r hr hl paid
  have spare : Reserve S B h Q L := reserve_sub r' subset_union_right
  obtain ⟨R',hr',L',hl',T',ht',wt',rem',pk',paid'⟩ := later L hl spare
  have base : (P∪Q)\(R∪R') = (P\R)∪(Q\R') := by
    ext z; have hpq : z ∈ P → z ∉ Q := fun hz ↦ disjoint_left.mp d hz
    have := @hr z; have := @hr' z; simp only [mem_sdiff,mem_union]; tauto
  have spokes : J\L' = (J\L) ∪ (L\L') := (sdiff_union_sdiff_cancel hl hl').symm
  have dpj : Disjoint P J := dj.mono_left subset_union_left
  have dqj : Disjoint Q J := dj.mono_left subset_union_right
  refine ⟨R∪R',union_subset_union hr hr',L',hl'.trans hl,T∪T',union_subset ht ht',?_,?_,?_,?_⟩
  · calc k*(T∪T').card ≤ k*(T.card+T'.card) := Nat.mul_le_mul_left _ (card_union_le ..)
         _ = k*T.card + k*T'.card := Nat.mul_add ..
         _ ≤ m*B.card + n*B.card := Nat.add_le_add wt wt'
         _ = _ := (Nat.add_mul ..).symm
  · have sub : inside (R∪R') (S\(T∪T')) ⊆ inside R (S\T) ∪ inside R' (S\T') := by
      apply edge_sub; intro x y; simp only [mem_union,mem_inside,mem_sdiff]; tauto
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add rem rem'))
  · rw [base,spokes,show ((P\R)∪(Q\R')) ∪ ((J\L)∪(L\L')) = ((P\R)∪(J\L)) ∪ ((Q\R')∪(L\L')) by ac_rfl]
    apply pk.join pk'; apply Finset.disjoint_union_left.mpr
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨d.mono sdiff_subset sdiff_subset,dpj.mono sdiff_subset (sdiff_subset.trans hl)⟩,
      ⟨dqj.symm.mono sdiff_subset sdiff_subset,sdiff_disjoint.mono_right sdiff_subset⟩⟩
  · intro v hv
    rw [base,spokes,degree_union (d.mono sdiff_subset sdiff_subset),degree_union (sdiff_disjoint.mono_right sdiff_subset)]
    exact Nat.add_le_add (paid v hv) (paid' v hv)

theorem adjust {S B : Finset V} {F J : Edges V} {k m a c k' m' a' c' : ℕ}
    (batch : Clean S B F J k m a c) (marks : ∀ t, k*t ≤ m*B.card → k'*t ≤ m'*B.card)
    (pieces : a ≤ a') (leftover : c ≤ c') : Clean S B F J k' m' a' c' := by
  obtain ⟨R,hr,L,hl,T,ht,wt,rem,pk,paid⟩ := batch
  exact ⟨R,hr,L,hl,T,ht,marks _ wt,rem.trans leftover,pk.mono pieces,paid⟩

/-- An entire small base batch can be paid as singles without spending a spoke. -/
theorem singles (S B : Finset V) (F J : Edges V) (k : ℕ) : Clean S B F J k 0 F.card 0 := by
  refine ⟨∅,empty_subset _,J,Subset.rfl,∅,empty_subset _,by simp,by simp [inside,cross],?_,?_⟩
  · simpa using Pack.singles F
  · simp [nbr]

end EG.Outer.Bands
