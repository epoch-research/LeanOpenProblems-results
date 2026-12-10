import FormalConjecturesUtil

/-! # Selecting small reservoirs for large test sets and dense bipartite links -/

open Finset
open scoped Classical
namespace EGNets
set_option maxHeartbeats 1200000
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

private theorem highHit {A : Finset V} {F : I → Finset V} {J : Finset I}
    {C f : ℕ} (hJ : J.Nonempty) (hf : 0 < f) (hC : A.card ≤ C*f)
    (hsub : ∀ i∈J, F i ⊆ A) (hbig : ∀ i∈J, f ≤ (F i).card) :
    ∃ x∈A, J.card ≤ C * (J.filter (fun i ↦ x ∈ F i)).card := by
  classical
  have hA : A.Nonempty := by
    obtain ⟨j,hj⟩ := hJ
    obtain ⟨x,hx⟩ := card_pos.mp (hf.trans_le (hbig j hj))
    exact ⟨x,hsub j hj hx⟩
  obtain ⟨x,hx,hm⟩ := A.exists_max_image (fun x ↦ (J.filter (fun i ↦ x∈ F i)).card) hA
  have hrd (i) (hi : i ∈ J) : A.filter (fun x ↦ x ∈ F i) = F i := by
    ext y; simp [mem_filter]; exact fun hy ↦ hsub i hi hy
  have h := Finset.card_mul_le_card_mul (r := fun i x ↦ x ∈ F i) (s := J) (t := A)
    (m := f) (n := (J.filter fun i ↦ x∈ F i).card) (fun i hi ↦ ?_) hm
  · refine ⟨x,hx,?_⟩
    have hh := (h.trans (Nat.mul_le_mul_right _ hC))
    rw [Nat.mul_right_comm] at hh
    exact Nat.le_of_mul_le_mul_right hh hf
  · change f ≤ (A.filter (fun x ↦ x ∈ F i)).card
    rw [hrd i hi]; exact hbig _ hi

private theorem halfHit {A : Finset V} {F : I → Finset V} (J : Finset I)
    {C f : ℕ} (hf : 0 < f) (hc : 0 < C) (hC : A.card ≤ C*f)
    (hsub : ∀ i∈J, F i ⊆ A) (hbig : ∀ i∈J, f ≤ (F i).card) :
    ∃ U ⊆ A, U.card ≤ C ∧ 2*(J.filter (fun i ↦ Disjoint (F i) U)).card ≤ J.card := by
  classical
  let bad (U : Finset V) := J.filter (fun i ↦ Disjoint (F i) U)
  have main (t : ℕ) : ∃ U ⊆ A, U.card ≤ t ∧
      (2*(bad U).card ≤ J.card ∨ 2*C*(bad U).card + t*J.card ≤ 2*C*J.card) := by
    induction t with
    | zero => exact ⟨∅,empty_subset _,by simp,Or.inr (by simp [bad])⟩
    | succ t ih =>
      obtain ⟨U,hU,hUc,hm⟩ := ih
      by_cases hdone : 2*(bad U).card ≤ J.card
      · exact ⟨U,hU,by omega,Or.inl hdone⟩
      have ht := hm.resolve_left hdone
      have hne : (bad U).Nonempty := card_pos.mp (by omega)
      obtain ⟨x,hx,hx'⟩ := highHit hne hf hC (fun i hi ↦ hsub i (mem_filter.mp hi).1)
        (fun i hi ↦ hbig i (mem_filter.mp hi).1)
      have hd : bad (insert x U) = (bad U).filter (fun i ↦ x ∉ F i) := by
        ext i; simp [bad, disjoint_insert_right]; tauto
      have hcut : (bad (insert x U)).card + ((bad U).filter fun i ↦ x∈ F i).card = (bad U).card := by
        rw [hd, Nat.add_comm, card_filter_add_card_filter_not]
      refine ⟨insert x U,insert_subset hx hU, (card_insert_le _ _).trans (by omega), Or.inr ?_⟩
      have h' : J.card ≤ (2*C)*((bad U).filter fun i ↦ x∈ F i).card := by nlinarith
      nlinarith [congrArg (fun n : ℕ ↦ (2*C)*n) hcut]
  obtain ⟨U,hU,hUc,hm⟩ := main C
  refine ⟨U,hU,hUc,hm.elim id (fun h ↦ ?_)⟩
  have hh : C * (2 * (bad U).card) ≤ C * J.card := by nlinarith
  exact Nat.le_of_mul_le_mul_left hh hc

private theorem oneHit {A : Finset V} {F : I → Finset V} {C f : ℕ}
    (hf : 0 < f) (hc : 0 < C) (hC : A.card ≤ C*f) (l : ℕ) (J : Finset I)
    (hsub : ∀ i∈J, F i ⊆ A) (hbig : ∀ i∈J, f ≤ (F i).card) (hJ : J.card < 2^l) :
    ∃ U ⊆ A, U.card ≤ C*l ∧ ∀ i∈J, ¬Disjoint (F i) U := by
  classical
  induction l generalizing J with
  | zero =>
    have := card_eq_zero.mp (show J.card = 0 by simpa using hJ)
    subst J; simp
  | succ l ih =>
    obtain ⟨U,hU,hUc,hB⟩ := halfHit J hf hc hC hsub hbig
    let B := J.filter (fun i ↦ Disjoint (F i) U)
    have hB' : B.card < 2^l := by
      change 2*B.card ≤ J.card at hB
      rw [pow_succ] at hJ
      omega
    obtain ⟨T,hT,hTc,hm⟩ := ih B (fun i hi ↦ hsub i (mem_filter.mp hi).1)
      (fun i hi ↦ hbig i (mem_filter.mp hi).1) hB'
    refine ⟨U ∪ T,union_subset hU hT,(card_union_le _ _).trans (by nlinarith),?_⟩
    intro i hi hd
    have h₁ := hd.mono_right (subset_union_left (s₂ := T) (s₁ := U))
    have h₂ := hd.mono_right (subset_union_right (s₂ := T) (s₁ := U))
    exact hm i (mem_filter.mpr ⟨hi,h₁⟩) h₂

/-- Deterministic tiny reservoir: every member of a family of fewer than `2^L` sets
of size `≥ K+f` receives at least `K` sampled points, at total cost `K*C*L` where
`C` is any positive upper bound for the ambient-size/minimum-size ratio. -/
theorem multiHit {A : Finset V} {J : Finset I} {F : I → Finset V} {K C L f : ℕ}
    (hf : 0<f) (hc : 0<C) (hC : A.card ≤ C*f) (hJ : J.card < 2^L)
    (hsub : ∀ i∈J, F i ⊆ A) (hbig : ∀ i∈J, K+f ≤ (F i).card) :
    ∃ U ⊆ A, U.card ≤ K*(C*L) ∧ ∀ i∈J, K ≤ (F i ∩ U).card := by
  classical
  have main (k : ℕ) (hk : k ≤ K) :
      ∃ U ⊆ A, U.card ≤ k*(C*L) ∧ ∀ i∈J, k ≤ (F i ∩ U).card := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,by simp, by simp⟩
    | succ k ih =>
      obtain ⟨U,hU,hUc,hUs⟩ := ih (by omega)
      let B := J.filter (fun i ↦ (F i ∩ U).card ≤ k)
      have hF (i) (hi : i∈B) : f ≤ ((F i) \ U).card := by
        obtain ⟨hi,hk'⟩ := mem_filter.mp hi
        have := card_sdiff_add_card_inter (F i) U
        have := hbig _ hi
        omega
      obtain ⟨T,hT,hTc,hTs⟩ := oneHit (F := fun i ↦ F i \ U) hf hc hC L B
        (fun i hi ↦ sdiff_subset.trans (hsub _ (mem_filter.mp hi).1)) hF
        ((card_filter_le _ _).trans_lt hJ)
      refine ⟨U ∪ T, union_subset hU hT, (card_union_le _ _).trans (by nlinarith),?_⟩
      intro i hi
      by_cases h : (F i ∩ U).card ≤ k
      · obtain ⟨x,hx,ht⟩ := Finset.not_disjoint_iff.mp (hTs _ (mem_filter.mpr ⟨hi,h⟩))
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        have hss : F i ∩ U ⊂ F i ∩ (U ∪ T) := by
          refine ⟨inter_subset_inter (Finset.Subset.refl _) subset_union_left,?_⟩
          intro hsu
          exact hn (mem_inter.mp (hsu (mem_inter.mpr ⟨hx,mem_union_right _ ht⟩))).2
        exact Nat.succ_le_of_lt ((hUs _ hi).trans_lt (card_lt_card hss))
      · exact (Nat.succ_le_of_lt (lt_of_not_ge h)).trans (card_le_card (inter_subset_inter (Finset.Subset.refl _) subset_union_left))
  exact main K le_rfl

/-- Selecting the `h` highest-weight points does not decrease the mean weight. -/
theorem topSubset (A : Finset V) (g : V → ℕ) (h : ℕ) (hh : h ≤ A.card) :
    ∃ U ⊆ A, U.card = h ∧ h*(A.sum g) ≤ A.card*(U.sum g) := by
  classical
  by_cases h0 : h=0
  · subst h; exact ⟨∅,empty_subset _,by simp, by simp⟩
  by_cases he : h=A.card
  · exact ⟨A,Subset.refl _,he.symm,by rw [he]⟩
  have hlt : h < A.card := lt_of_le_of_ne hh he
  obtain ⟨x,hx,hmin⟩ := A.exists_min_image g (card_pos.mp (by omega))
  let B := A.erase x
  have hB : B.card+1 = A.card := card_erase_add_one hx
  have hbs : B ⊆ A := erase_subset _ _
  have hd : B.sum g + g x = A.sum g := sum_erase_add _ _ hx
  have ha : B.card*g x ≤ B.sum g := B.card_nsmul_le_sum _ _ (fun y hy ↦ hmin y (hbs hy))
  have hAvg : B.card*A.sum g ≤ A.card*B.sum g := by rw [← hd, ← hB]; nlinarith
  obtain ⟨U,hU,hUc,hM⟩ := topSubset B g h (by omega)
  refine ⟨U,hU.trans hbs,hUc, Nat.le_of_mul_le_mul_left (c := B.card) ?_ (by omega)⟩
  calc B.card*(h*A.sum g) = h*(B.card*A.sum g) := by ring
    _ ≤ h*(A.card*B.sum g) := Nat.mul_le_mul_left _ hAvg
    _ = A.card*(h*B.sum g) := by ring
    _ ≤ A.card*(B.card*U.sum g) := Nat.mul_le_mul_left _ hM
    _ = B.card*(A.card*U.sum g) := by ring
termination_by A.card
decreasing_by change B.card < A.card; omega

lemma card_interedges_sum (A : Finset V) (B : Finset I) (r : V → I → Prop) [DecidableRel r] :
    (Rel.interedges r A B).card = ∑ a ∈ A, (B.filter (r a)).card := by
  rw [Rel.interedges_eq_biUnion, card_biUnion]
  · simp
  · intro a _ b _ hab
    simp only [Finset.disjoint_left, mem_map]
    rintro p ⟨y,hy,rfl⟩ ⟨z,hz,hz'⟩
    exact hab (congrArg Prod.fst hz').symm

/-- Deterministically sample many edges of a dense relation into prescribed-size
subsets of its shores. No pseudorandomness is required of the relation. -/
theorem denseSubpair (A : Finset V) (B : Finset I) (r : V → I → Prop) [DecidableRel r]
    (h k : ℕ) (hh : h ≤ A.card) (hk : k ≤ B.card) :
    ∃ U ⊆ A, ∃ T ⊆ B, U.card = h ∧ T.card = k ∧
      h*k*(Rel.interedges r A B).card ≤ A.card*B.card*(Rel.interedges r U T).card := by
  classical
  obtain ⟨U,hU,hUc,h₁⟩ := topSubset A (fun x ↦ (B.filter (r x)).card) h hh
  obtain ⟨T,hT,hTc,h₂⟩ := topSubset B (fun y ↦ (U.filter (fun x ↦ r x y)).card) k hk
  refine ⟨U,hU,T,hT,hUc,hTc,?_⟩
  rw [← card_interedges_sum, ← card_interedges_sum] at h₁
  have heq (S : Finset I) : (Rel.interedges r U S).card = ∑ y ∈ S, (U.filter fun x ↦ r x y).card :=
    (card_interedges_sum U S r).trans (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r)
  rw [← heq, ← heq] at h₂
  calc h*k*_ = k*(h*(Rel.interedges r A B).card) := by ring
    _ ≤ k*(A.card*(Rel.interedges r U B).card) := Nat.mul_le_mul_left _ h₁
    _ = A.card*(k*(Rel.interedges r U B).card) := by ring
    _ ≤ A.card*(B.card*(Rel.interedges r U T).card) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

end EGNets
