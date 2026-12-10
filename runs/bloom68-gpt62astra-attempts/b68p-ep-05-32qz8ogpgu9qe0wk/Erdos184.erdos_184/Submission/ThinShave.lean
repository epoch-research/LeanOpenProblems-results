import Submission.ThinRouter

/-! Weak order shaving. Cut cost is charged to the product of shore sizes;
these charges telescope against the square of the order. -/
namespace EG184.Thin
open Finset Kernel

private lemma inside_pair {E : ES} {S : Block} {u v : ℕ} (he : s(u,v) ∈ E) (hu : u ∈ S) (hv : v ∈ S) :
    s(u,v) ∈ inside E S := by
  classical
  apply mem_filter.mpr; refine ⟨he,?_⟩
  intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

private lemma split_edges {E : ES} {A X : Block} (hA : verts E ⊆ A) :
    E ⊆ (inside E X ∪ inside E (A \ X)) ∪ cross E (A \ X) X := by
  intro e; induction e using Sym2.ind with | _ u v =>
    intro he
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · exact mem_union_left _ (mem_union_left _ (inside_pair he hu hv))
    · exact mem_union_right _ (mem_cross.mpr ⟨v,mem_sdiff.mpr ⟨hA (right_v he),hv⟩,u,hu,swap_mem.mp he,Sym2.eq_swap⟩)
    · exact mem_union_right _ (mem_cross.mpr ⟨u,mem_sdiff.mpr ⟨hA (left_v he),hu⟩,v,hv,he,rfl⟩)
    · exact mem_union_left _ (mem_union_right _ (inside_pair he (mem_sdiff.mpr ⟨hA (left_v he),hu⟩) (mem_sdiff.mpr ⟨hA (right_v he),hv⟩)))

private lemma strip_split {E : ES} {A X : Block} {R T : ES} (hA : verts E ⊆ A) (hX : X ⊆ A)
    (hr : Strip (inside E X) R X.card) (ht : Strip (inside E (A \ X)) T (A \ X).card) :
    ∃ Z, Strip E Z A.card ∧ Z.card ≤ R.card + T.card + cut E X (A \ X) := by
  let Y := A \ X
  let P := inside E X \ R
  let Q := inside E Y \ T
  have hdis : Disjoint P Q := by
    apply disjoint_left.mpr; intro e; induction e using Sym2.ind with | _ u v =>
      intro hp hq
      have hu := verts_inside E X (left_v (mem_sdiff.mp hp).1)
      have hu' := verts_inside E Y (left_v (mem_sdiff.mp hq).1)
      exact (mem_sdiff.mp hu').2 hu
  have hsub : P ∪ Q ⊆ E := union_subset (sdiff_subset.trans (inside_sub ..)) (sdiff_subset.trans (inside_sub ..))
  have hc : X.card+Y.card = A.card := (Nat.add_comm ..).trans (card_sdiff_add_card_eq_card hX)
  refine ⟨E \ (P ∪ Q), ⟨sdiff_subset,by rw [Finset.sdiff_sdiff_eq_self hsub,← hc]; exact hr.2.add ht.2 hdis⟩,?_⟩
  have hs : E \ (P ∪ Q) ⊆ (R ∪ T) ∪ cross E Y X := by
    intro e he; obtain ⟨he,hn⟩ := mem_sdiff.mp he
    rcases mem_union.mp (split_edges hA he) with h | h
    · apply mem_union_left; rcases mem_union.mp h with h | h
      · apply mem_union_left; by_contra hf; exact hn (mem_union_left _ (mem_sdiff.mpr ⟨h,hf⟩))
      · apply mem_union_right; by_contra hf; exact hn (mem_union_right _ (mem_sdiff.mpr ⟨h,hf⟩))
    · exact mem_union_right _ h
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (cross_size ..)))

private theorem shave_aux (endp : EndPaths ℕ) (E : ES) (A : Block) (s : ℕ)
    (hs : 16 ≤ s) (hu : A.card ≤ s^100) (hE : Simple E) (hA : verts E ⊆ A) :
    ∃ R, Strip E R A.card ∧ R.card*s ≤ A.card*s^100 + A.card^2 := by
  classical
  by_cases hsmall : A.card ≤ s^99
  · refine ⟨E,strip_le (Strip.refl E) (Nat.zero_le _),?_⟩
    have hm := (card_le_card (all_cross hA)).trans (cross_size' ..)
    calc
      _ ≤ (A.card*s^99)*s := Nat.mul_le_mul_right _ (hm.trans (Nat.mul_le_mul_left _ hsmall))
      _ = A.card*s^100 := by ring
      _ ≤ _ := Nat.le_add_right ..
  by_cases hd : DenseCuts E A s
  · obtain ⟨U,_,hU,router⟩ := dense_router hs (Nat.lt_of_not_ge hsmall) hu hA hd
    obtain ⟨R,hR,hc⟩ := close_endpaths endp E A U _ hE hA router
    have hp : 0 < s := by omega
    have hscale : 2*s ≤ s^100 := calc
      _ ≤ s*s := Nat.mul_le_mul_right _ (by omega)
      _ = s^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
    refine ⟨R,hR,?_⟩
    calc
      _ ≤ (2*A.card + U.card*A.card)*s := Nat.mul_le_mul_right _ hc
      _ = A.card*(2*s) + (U.card*s)*A.card := by ring
      _ ≤ A.card*s^100 + A.card*A.card := Nat.add_le_add (Nat.mul_le_mul_left _ hscale) (Nat.mul_le_mul_right _ hU)
      _ = _ := by ring
  · unfold DenseCuts at hd; push Not at hd
    obtain ⟨X,hX,hne,hne',hcut⟩ := hd
    let Y := A \ X
    have hc : Y.card+X.card = A.card := card_sdiff_add_card_eq_card hX
    have hx := card_pos.mpr hne
    have hy : 0 < Y.card := card_pos.mpr hne'
    obtain ⟨R,hr,hR⟩ := shave_aux endp (inside E X) X s hs ((card_le_card hX).trans hu)
      (hE.mono (inside_sub ..)) (verts_inside ..)
    obtain ⟨T,ht,hT⟩ := shave_aux endp (inside E Y) Y s hs (by omega)
      (hE.mono (inside_sub ..)) (verts_inside ..)
    obtain ⟨Z,hZ,hsize⟩ := strip_split hA hX hr ht
    refine ⟨Z,hZ,?_⟩
    change s*cut E X Y ≤ X.card*Y.card at hcut
    change Z.card ≤ R.card+T.card+cut E X Y at hsize
    calc
      _ ≤ (R.card+T.card+cut E X Y)*s := Nat.mul_le_mul_right _ hsize
      _ = R.card*s+T.card*s+s*cut E X Y := by ring
      _ ≤ (X.card*s^100+X.card^2)+(Y.card*s^100+Y.card^2)+X.card*Y.card := Nat.add_le_add (Nat.add_le_add hR hT) hcut
      _ ≤ _ := by rw [← hc]; nlinarith
termination_by A.card
decreasing_by
  all_goals have := card_sdiff_add_card_eq_card hX; have := card_pos.mpr hne'; omega

/-- At scale `s`, all orders up to `s^100` admit shaving to average edge count
at most `2*s^99`, at a bill of just the ambient order. -/
theorem order_shave (endp : EndPaths ℕ) (E : ES) (A : Block) (s : ℕ) (hs : 16 ≤ s)
    (hu : A.card ≤ s^100) (hE : Simple E) (hA : verts E ⊆ A) :
    ∃ R, Strip E R A.card ∧ R.card ≤ 2*A.card*s^99 := by
  obtain ⟨R,hR,hc⟩ := shave_aux endp E A s hs hu hE hA
  refine ⟨R,hR,Nat.le_of_mul_le_mul_right (c := s) ?_ (by omega)⟩
  calc
    _ ≤ A.card*s^100 + A.card^2 := hc
    _ ≤ A.card*s^100 + A.card*s^100 := Nat.add_le_add_left (by rw [pow_two]; exact Nat.mul_le_mul_left _ hu) _
    _ = _ := by ring

end EG184.Thin
