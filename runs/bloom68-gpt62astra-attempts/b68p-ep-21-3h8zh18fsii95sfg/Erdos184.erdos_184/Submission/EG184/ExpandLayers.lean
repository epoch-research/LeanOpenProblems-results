import Submission.EG184.ExpandBulk

/-!
# Uniform predecessor lists for an expanding graph

For target `y` the zeroth layer is its entire neighborhood. From a cumulative
layer `W` we add every vertex having at least `d |W| / (2N)` neighbors in `W`.
As long as the next layer is not full, both shores have size at least `d/2`.
At most half the expansion lower bound can be accounted for by vertices not
added. This gives `d² ≤ 4 N |new|`, and hence depth at most `4 k²`.
-/

open SimpleGraph

namespace EG184.Expand

variable {V : Type*} [Fintype V]

open Classical in
private noncomputable def advance (J : SimpleGraph V) (d : ℕ) (W : Finset V) : Finset V :=
  W ∪ Finset.univ.filter fun v ↦ d*W.card ≤ 2*Fintype.card V*(nb J v W).card

private theorem mem_advance {J : SimpleGraph V} {d : ℕ} {W : Finset V} {v : V} :
    v ∈ advance J d W ↔ v ∈ W ∨ d*W.card ≤ 2*Fintype.card V*(nb J v W).card := by
  classical
  simp [advance]

open Classical in
/-- The new layer, unless it finishes the graph, pays for `d²/(4N)` vertices.
All comparisons are cross-multiplied, so there is no rounding of thresholds. -/
private theorem advance_growth {J : SimpleGraph V} {d : ℕ} (hN : 0 < Fintype.card V)
    (he : ExpOn J Finset.univ (d : ℝ)) (hdeg : ∀ v, d ≤ (nb J v Finset.univ).card)
    (W : Finset V) (hW : d ≤ W.card) (hmiss : advance J d W ≠ Finset.univ) :
    d^2 ≤ 4*Fintype.card V*(advance J d W \ W).card := by
  classical
  let N := Fintype.card V
  let W' := advance J d W
  let C := Finset.univ \ W
  let A := W' \ W
  let D := C \ A
  let m := min W.card C.card
  have hWN : W.card ≤ N := Finset.card_le_univ _
  have hCN : C.card ≤ N := Finset.card_le_univ _
  have hAC : A ⊆ C := fun _ hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩
  have hnot (v : V) (hv : v ∉ W') : 2*N*(nb J v W).card ≤ d*W.card :=
    (lt_of_not_ge fun h ↦ hv (mem_advance.mpr (.inr h))).le
  -- A vertex still missing has at most d/2 earlier neighbors.
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W' := by
    by_contra! h
    exact hmiss (Finset.eq_univ_of_forall h)
  have hhalf : 2*(nb J v W).card ≤ d := by
    apply Nat.le_of_mul_le_mul_left (c := N) _ hN
    calc N*(2*(nb J v W).card) = 2*N*(nb J v W).card := by ring
         _ ≤ d*W.card := hnot v hv
         _ ≤ N*d := (Nat.mul_le_mul_left d hWN).trans_eq (Nat.mul_comm ..)
  have hsplit := cut_split_right J (Finset.subset_univ W) {v}
  simp only [cut_singleton] at hsplit
  change (nb J v Finset.univ).card = (nb J v C).card + (nb J v W).card at hsplit
  have hdm : d ≤ 2*m := by
    have h := hdeg v
    have hc := card_nb_le J v C
    dsimp only [m]; omega
  -- Split the incidence count into newly added vertices and vertices still missing.
  have hexp : d*m ≤ cut J C W := by
    have h := he W (Finset.subset_univ _)
    rw [cut_comm] at h
    exact_mod_cast h
  have hcut := cut_split_left J hAC W
  change cut J C W = cut J D W + cut J A W at hcut
  have hbad : 2*N*cut J D W ≤ N*(d*m) := calc
    2*N*cut J D W = ∑ v ∈ D, 2*N*(nb J v W).card := by rw [cut_eq_sum_nb, Finset.mul_sum]
    _ ≤ ∑ _v ∈ D, d*W.card := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hvC,hvA⟩ := Finset.mem_sdiff.mp hv
      exact hnot v fun hv' ↦ hvA (Finset.mem_sdiff.mpr ⟨hv',(Finset.mem_sdiff.mp hvC).2⟩)
    _ = D.card*(d*W.card) := Finset.sum_const_nat (fun _ _ ↦ rfl)
    _ ≤ C.card*(d*W.card) := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    _ ≤ N*(d*m) := by
      rcases le_total W.card C.card with h | h
      · rw [show m = W.card from min_eq_left h]; gcongr
      · rw [show m = C.card from min_eq_right h]
        calc C.card*(d*W.card) = W.card*(d*C.card) := by ring
             _ ≤ N*(d*C.card) := Nat.mul_le_mul_right _ hWN
  have hgood : d*m ≤ 2*cut J A W := by
    apply Nat.le_of_mul_le_mul_left (c := N) _ hN
    have h := Nat.mul_le_mul_left (2*N) hexp
    rw [hcut, Nat.mul_add, mul_assoc 2 N (d*m)] at h
    have h' : N*(d*m) ≤ 2*N*cut J A W := by omega
    exact h'.trans_eq (by ring)
  have hcap : cut J A W ≤ N*A.card := calc
    cut J A W ≤ (A ×ˢ W).card := Finset.card_filter_le ..
    _ = W.card*A.card := by rw [Finset.card_product, Nat.mul_comm]
    _ ≤ N*A.card := Nat.mul_le_mul_right _ hWN
  calc d^2 = d*d := by ring
       _ ≤ d*(2*m) := Nat.mul_le_mul_left _ hdm
       _ = 2*(d*m) := by ring
       _ ≤ 2*(2*cut J A W) := Nat.mul_le_mul_left _ hgood
       _ ≤ 2*(2*(N*A.card)) := by gcongr
       _ = 4*N*A.card := by ring

/-- Abstract rank data. `L y x` is a large list of neighbors of `x`; for
positive rank every entry is of strictly smaller rank towards `y`. Rank zero
certifies an actual edge to `y` (not necessarily still unused). -/
theorem exists_rank_lists {J : SimpleGraph V} {k : ℕ} (hk : 10000 ≤ k)
    (hN : Fintype.card V ≤ k^100) (hN2 : 2 ≤ Fintype.card V)
    (he : ExpOn J Finset.univ ((k:ℝ)^99)) :
    ∃ (r : V → V → ℕ) (L : V → V → Finset V),
      (∀ y x, r y x ≤ 4*k^2) ∧ (∀ y x, r y x = 0 → J.Adj y x) ∧
      (∀ y x, 2*k^97 ≤ (L y x).card) ∧ (∀ y x, L y x ⊆ nb J x Finset.univ) ∧
      ∀ y x, 0 < r y x → ∀ z ∈ L y x, r y z < r y x := by
  classical
  let N := Fintype.card V
  let d := k^99
  let T := 4*k^2
  let W (y : V) : ℕ → Finset V := Nat.rec (nb J y Finset.univ) fun _ A ↦ advance J d A
  have hN0 : 0 < N := by dsimp [N]; omega
  have hk0 : 0 < k := by omega
  have hd0 : 0 < d := pow_pos hk0 _
  have he' : ExpOn J Finset.univ (d : ℝ) := by simpa only [d, Nat.cast_pow] using he
  have hdeg (x : V) : d ≤ (nb J x Finset.univ).card := by
    exact_mod_cast expOn_min_neighbors he' (by simpa only [Finset.card_univ] using hN2) (Finset.mem_univ x)
  have zero (y : V) : W y 0 = nb J y Finset.univ := rfl
  have succ (y : V) (i : ℕ) : W y (i+1) = advance J d (W y i) := rfl
  have hmono (y : V) : Monotone (W y) := monotone_nat_of_le_succ fun i _ hx ↦ mem_advance.mpr (.inl hx)
  have hW (y : V) (i : ℕ) : d ≤ (W y i).card :=
    (hdeg y).trans (Finset.card_le_card (hmono y (Nat.zero_le i)))
  have all (y : V) : W y T = Finset.univ := by
    by_contra hmiss
    have step (i : ℕ) (hi : i < T) : 4*(W y i).card + k^98 ≤ 4*(W y (i+1)).card := by
      have hm : advance J d (W y i) ≠ Finset.univ := by
        intro hall
        have hsub := hmono y (show i+1 ≤ T from hi)
        rw [succ, hall] at hsub
        exact hmiss (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
      have hg := advance_growth hN0 he' hdeg (W y i) (hW y i) hm
      rw [← succ] at hg
      let a := (W y (i+1) \ W y i).card
      have hinc : k^98 ≤ 4*a := by
        apply Nat.le_of_mul_le_mul_left (c := k^100) _ (pow_pos hk0 _)
        calc k^100*k^98 = d^2 := by dsimp [d]; ring
             _ ≤ 4*N*a := hg
             _ ≤ 4*k^100*a := by gcongr
             _ = k^100*(4*a) := by ring
      have hc : a + (W y i).card = (W y (i+1)).card :=
        Finset.card_sdiff_add_card_eq_card (hmono y (Nat.le_succ i))
      omega
    have grow (i : ℕ) (hi : i ≤ T) : 4*(W y 0).card + i*k^98 ≤ 4*(W y i).card := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.succ_mul i]
        have h := step i hi
        have h' := ih (Nat.le_of_succ_le hi)
        omega
    have hg := grow T le_rfl
    rw [show T*k^98 = 4*k^100 by dsimp [T]; ring] at hg
    have hp := hW y 0
    have hsize := (Finset.card_le_univ (W y T)).trans hN
    omega
  have reached (y x : V) : ∃ i, x ∈ W y i := ⟨T,by rw [all]; exact Finset.mem_univ _⟩
  let dec (y x : V) : DecidablePred (fun i ↦ x ∈ W y i) := fun _ ↦ Classical.propDecidable _
  let r (y x : V) := @Nat.find _ (dec y x) (reached y x)
  have entry (y x : V) : x ∈ W y (r y x) := @Nat.find_spec _ (dec y x) (reached y x)
  have first (y x : V) {i : ℕ} (hx : x ∈ W y i) : r y x ≤ i :=
    @Nat.find_min' _ (dec y x) (reached y x) i hx
  have new_entry {y x : V} {i : ℕ} (hr : r y x = i+1) :
      d*(W y i).card ≤ 2*N*(nb J x (W y i)).card := by
    have hx := entry y x
    rw [hr, succ, mem_advance] at hx
    exact hx.resolve_left fun h ↦ (by have := first y x h; omega)
  let old (y x : V) := if r y x = 0 then Finset.univ else W y (r y x - 1)
  let L (y x : V) := nb J x (old y x)
  refine ⟨r,L,fun y x ↦ first y x (by rw [all]; exact Finset.mem_univ _),?_,?_,?_,?_⟩
  · intro y x hr
    have hx := entry y x
    rw [hr, zero] at hx
    exact (mem_nb.mp hx).2
  · intro y x
    cases hr : r y x with
    | zero =>
      simp only [L,old,hr,if_true]
      apply le_trans _ (hdeg x)
      have hk2 : 2 ≤ k^2 := by nlinarith only [hk0, hk, Nat.le_mul_self k]
      calc 2*k^97 ≤ k^2*k^97 := Nat.mul_le_mul_right _ hk2
           _ = d := by dsimp [d]; ring
    | succ i =>
      simp only [L,old,hr,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      apply Nat.le_of_mul_le_mul_left (c := 2*k^100) _ (by positivity)
      calc 2*k^100*(2*k^97) = k^197*4 := by ring
           _ ≤ k^197*k := Nat.mul_le_mul_left _ (by omega)
           _ = d*d := by dsimp [d]; ring
           _ ≤ d*(W y i).card := Nat.mul_le_mul_left _ (hW y i)
           _ ≤ 2*N*(nb J x (W y i)).card := new_entry hr
           _ ≤ _ := by gcongr
  · intro y x z hz
    exact mem_nb.mpr ⟨Finset.mem_univ _,(mem_nb.mp hz).2⟩
  · intro y x hpos z hz
    cases hr : r y x with
    | zero => omega
    | succ i =>
      have hz' : z ∈ W y i := by simpa [L,old,hr] using (mem_nb.mp hz).1
      exact Nat.lt_succ_of_le (first y z hz')

open Classical in
/-- Two disjoint tests per ordered pair. Hitting all tests `b` times gives
`2*b` bin vertices in each original list. This extra factor lets the router
exclude the used neighbors of the target as well as those of its current tip. -/
theorem exists_split_tests {J : SimpleGraph V} (L : V → V → Finset V) {m : ℕ}
    (hsize : ∀ y x, 2*m ≤ (L y x).card) (hn : ∀ y x, L y x ⊆ nb J x Finset.univ) :
    ∃ D : Finset (Finset V), D.card ≤ 2*(Fintype.card V)^2 ∧
      (∀ s ∈ D, s.card = m ∧ ∃ v, s ⊆ nb J v Finset.univ) ∧
      ∀ (B : Finset V) (b : ℕ), (∀ s ∈ D, b ≤ (s ∩ B).card) →
        ∀ y x, 2*b ≤ (L y x ∩ B).card := by
  classical
  let raw (i : V × V) := L i.1 i.2
  have large (i : V × V) : 2*m ≤ (raw i).card := hsize ..
  have h₁ (i : V × V) : ∃ A ⊆ raw i, A.card = m :=
    Finset.exists_subset_card_eq (by have := large i; omega)
  choose A hA eA using h₁
  have h₂ (i : V × V) : ∃ C ⊆ raw i \ A i, C.card = m := by
    apply Finset.exists_subset_card_eq
    have := Finset.card_sdiff_add_card_eq_card (hA i)
    have := large i; have := eA i; omega
  choose C hC eC using h₂
  let I : Finset (V × V) := Finset.univ
  let D := I.image A ∪ I.image C
  have memA (i) : A i ∈ D := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have memC (i) : C i ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨D,?_,?_,?_⟩
  · have hI : I.card = (Fintype.card V)^2 := by simp [I, pow_two]
    calc D.card ≤ (I.image A).card + (I.image C).card := Finset.card_union_le ..
         _ ≤ I.card + I.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
         _ = _ := by rw [hI, two_mul]
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨eA i, i.2, (hA i).trans (hn ..)⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨eC i, i.2, (hC i).trans (Finset.sdiff_subset.trans (hn ..))⟩
  · intro B b hit y x
    let i := (y,x)
    have ha := hit _ (memA i)
    have hc := hit _ (memC i)
    have hsub : C i ∩ B ⊆ (raw i ∩ B) \ (A i ∩ B) := by
      intro z hz
      obtain ⟨hzC,hzB⟩ := Finset.mem_inter.mp hz
      obtain ⟨hzL,hzA⟩ := Finset.mem_sdiff.mp (hC i hzC)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hzL,hzB⟩,fun h ↦ hzA (Finset.mem_inter.mp h).1⟩
    have hcount := Finset.card_le_card hsub
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_right (u := B) (hA i))
    change 2*b ≤ (raw i ∩ B).card
    omega

end EG184.Expand
