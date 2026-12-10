import Submission.ThinBasic
import Submission.ThinHit

/-! In a piece without a cheap cut, breadth-first growth with a large
predecessor threshold supplies a short fault-tolerant router. Only the finitely
many predecessor neighborhoods of these fixed breadth-first searches are sampled. -/
namespace EG.Thin
open SimpleGraph

/-- Count oriented crossing pairs going from `B` to `A`. -/
def cross (E : ES) (A B : VS) : ℕ := ∑ y ∈ B, (nb E y A).card

/-- There is no cheap cut when its crossing pairs are billed to the smaller side. -/
def Expands (b : ℕ) (S : VS) (E : ES) : Prop :=
  ∀ A ⊆ S, min A.card (S \ A).card * b^96 ≤ cross E A (S \ A)

/-- Arbitrary specified failures `F` are allowed provided vertices of high
failure degree are forbidden (`W`). Every link edge touches the reserve `U`. -/
def Router (b : ℕ) (S : VS) (E : ES) (U : VS) : Prop :=
  ∀ (F : ES) (W : VS), W.card ≤ b^62 → (∀ z ∈ S, z ∉ W → deg F z < b^60) →
  ∀ a ∈ S, a ∉ W → ∀ c ∈ S, c ∉ W → ∃ p : Full.Walk a c,
    p.IsPath ∧ p.length ≤ b^11 ∧ (∀ e ∈ p.edges, e ∈ atV E U \ F) ∧
    ∀ z ∈ p.support, z = a ∨ z = c ∨ z ∈ U \ W

private lemma minDeg {b : ℕ} {S : VS} {E : ES} (h : Expands b S E) (hs : 2 ≤ S.card) :
    ∀ x ∈ S, b^96 ≤ (nb E x S).card := by
  intro x hx
  let A := S.erase x
  have hA : A ⊆ S := Finset.erase_subset ..
  have he : S \ A = {x} := by ext y; simp [A]; aesop
  have ha : 1 ≤ A.card := by dsimp [A]; rw [Finset.card_erase_of_mem hx]; omega
  have hc := h A hA
  simp only [he, Finset.card_singleton, min_eq_right ha, one_mul, cross, Finset.sum_singleton] at hc
  exact hc.trans (Finset.card_le_card (Finset.filter_subset_filter _ hA))

private def step (b : ℕ) (S : VS) (E : ES) (T : VS) : VS :=
  T ∪ S.filter (fun y ↦ b^90 ≤ (nb E y T).card)

private lemma step_sub {b : ℕ} {S T : VS} {E : ES} (ht : T ⊆ S) : step b S E T ⊆ S :=
  Finset.union_subset ht (Finset.filter_subset ..)

/-- Grow by at least `b^90` vertices per layer unless all remaining vertices
can be attached. Otherwise few vertices have `b^90` predecessors, and the
remaining cut contradicts expansion (or minimum degree for a small complement). -/
private lemma growth {b : ℕ} {S T : VS} {E : ES} (hb : 2000 ≤ b) (hn : S.card ≤ b^100)
    (hx : Expands b S E) (hd : ∀ y ∈ S, b^96 ≤ (nb E y S).card)
    (ht : T ⊆ S) (hc : b^96 ≤ T.card) :
    step b S E T = S ∨ T.card + b^90 ≤ (step b S E T).card := by
  let B := S \ T
  let H := B.filter (fun y ↦ b^90 ≤ (nb E y T).card)
  have heq : step b S E T = T ∪ H := by ext y; simp [step, H, B]; tauto
  have hdt : Disjoint T H := Finset.disjoint_left.mpr fun y hy hy' ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy').1).2 hy
  have hb' : 1 ≤ b := by omega
  have s₂ := coeff_pow (k := 90) (j := 96) hb' (by omega : 2 ≤ b) (by decide)
  by_cases hl : 2*B.card < b^96
  · left; apply Finset.Subset.antisymm (step_sub ht); intro y hy
    by_cases hy' : y ∈ T
    · exact Finset.mem_union_left _ hy'
    · have hsum : nb E y S ⊆ nb E y T ∪ B := by
        intro z hz; obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
        by_cases hh : z ∈ T
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, he⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hh⟩)
      have := (Finset.card_le_card hsum).trans (Finset.card_union_le ..)
      have := hd y hy
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, by omega⟩)
  right; rw [heq, Finset.card_union_of_disjoint hdt]; apply Nat.add_le_add_left
  by_contra! hsmall
  have bound : cross E T B ≤ B.card*b^90 + H.card*b^100 := by
    calc cross E T B ≤ ∑ y ∈ B, (b^90 + if y ∈ H then b^100 else 0) := by
           apply Finset.sum_le_sum; intro y hy
           by_cases h : y ∈ H
           · simp only [h, if_true]
             exact ((Finset.card_filter_le ..).trans ((Finset.card_le_card ht).trans hn)).trans (by omega)
           · simp only [h, if_false, Nat.add_zero]; dsimp [H] at h; simp only [Finset.mem_filter, hy, true_and] at h; omega
         _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (show H ⊆ B from Finset.filter_subset ..)]; simp
  have h₁ : B.card*b^90 ≤ b^190 := (Nat.mul_le_mul_right _ ((Finset.card_le_card (show B ⊆ S from Finset.sdiff_subset)).trans hn)).trans_eq (by ring)
  have h₂ : H.card*b^100 ≤ b^190 := (Nat.mul_le_mul_right _ hsmall.le).trans_eq (by ring)
  have hh : b^96 ≤ 2 * min T.card B.card := by omega
  have h₃ := Nat.mul_le_mul_right (b^96) hh
  have h₄ := hx T ht
  change min T.card B.card * b^96 ≤ cross E T B at h₄
  have h₅ := coeff_pow (k := 190) (j := 192) hb' (by omega : 5 ≤ b) (by decide)
  have hp : 0 < b^190 := pow_pos (by omega : 0 < b) _
  have he : b^96*b^96 = b^192 := by ring
  rw [Nat.mul_assoc, he] at h₃; omega

private def level (b : ℕ) (S : VS) (E : ES) (x : ℕ) : ℕ → VS
  | 0 => nb E x S
  | i+1 => step b S E (level b S E x i)

private lemma level_sub (b : ℕ) (S : VS) (E : ES) (x i : ℕ) : level b S E x i ⊆ S := by
  induction i with
  | zero => exact Finset.filter_subset ..
  | succ i ih => exact step_sub ih

private lemma level_full {b : ℕ} {S : VS} {E : ES} (hb : 2000 ≤ b) (hn : S.card ≤ b^100)
    (hx : Expands b S E) (hd : ∀ y ∈ S, b^96 ≤ (nb E y S).card) {x : ℕ} (hm : x ∈ S) :
    level b S E x (b^10) = S := by
  have aux (i : ℕ) : level b S E x i = S ∨ b^96 + i*b^90 ≤ (level b S E x i).card := by
    induction i with
    | zero => right; simpa [level] using hd x hm
    | succ i ih =>
      rcases ih with hi | hi
      · left; apply Finset.Subset.antisymm (level_sub ..)
        calc S = level b S E x i := hi.symm
             _ ⊆ _ := Finset.subset_union_left
      · rcases growth hb hn hx hd (level_sub b S E x i) (by omega) with hh | hh
        · exact Or.inl hh
        · right; simp only [level, Nat.succ_mul]; omega
  rcases aux (b^10) with h | h
  · exact h
  · have := Finset.card_le_card (level_sub b S E x (b^10))
    rw [show b^10*b^90=b^100 by ring] at h
    have := pow_pos (by omega : 0 < b) 96; omega

lemma card_nb_le_deg (E : ES) (z : ℕ) (S : VS) : (nb E z S).card ≤ deg E z := by
  rw [← Finset.card_image_of_injective (nb E z S) (f := fun w ↦ s(z,w)) (fun _ _ ↦ Sym2.congr_right.mp)]
  apply Finset.card_le_card
  intro e he; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left ..⟩

/-- Produces actual walks in the original edges, avoiding the specified used
edges and visiting only the router at internal positions. -/
theorem exists_router {b : ℕ} {S : VS} {E : ES} (hv : Valid S E) (hb : 2000 ≤ b)
    (hn : S.card ≤ b^100) (hs : 2 ≤ S.card) (hx : Expands b S E) :
    ∃ U ⊆ S, U.card ≤ b^78 ∧ Router b S E U := by
  let m := b^10
  let D := fun (k : (ℕ × ℕ) × ℕ) ↦ nb E k.1.2 (level b S E k.1.1 k.2)
  let I := ((S ×ˢ S) ×ˢ Finset.range (m+1)).filter fun k ↦ b^90 ≤ (D k).card
  have hb' : 1 ≤ b := by omega
  have hmono (i j : ℕ) (h : i ≤ j) := Nat.pow_le_pow_right hb' h
  have hm : m+1 ≤ b^100 := by
    have := coeff_pow (k := 10) (j := 100) hb' (by omega : 2 ≤ b) (by decide)
    dsimp [m]; have := pow_pos (by omega : 0 < b) 10; omega
  have hI : I.card ≤ b^300 := by
    apply (Finset.card_filter_le ..).trans; simp only [Finset.card_product, Finset.card_range]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hn hn) hm).trans_eq (by ring)
  obtain ⟨U, hU, hUc, hh⟩ := multiCover I S D hb hn hI (by
    intro k hk; exact ⟨(Finset.filter_subset ..).trans (level_sub ..), (Finset.mem_filter.mp hk).2⟩)
  refine ⟨U, hU, hUc, ?_⟩
  intro F W hW hdeg a ha haw x hxs hxw
  have hd := minDeg hx hs
  have hfull : level b S E x m = S := level_full hb hn hx hd hxs
  -- A last hop into the root is not a threshold step: exclude its failed neighbors
  -- from every selection. The first hop from the other endpoint is always into U.
  let rootBad := nb F x S
  have rootSmall : rootBad.card < b^60 := (card_nb_le_deg ..).trans_lt (hdeg x hxs hxw)
  have select (z j : ℕ) (hz : z ∈ S) (hzw : z ∉ W) (hj : j ≤ m)
      (many : b^90 ≤ (nb E z (level b S E x j)).card) :
      ∃ w ∈ level b S E x j, w ∈ U \ W ∧ w ∉ rootBad ∧ s(z,w) ∈ atV E U \ F := by
    have hmem : ((x,z),j) ∈ I := Finset.mem_filter.mpr ⟨by simp [hxs, hz, Nat.lt_succ_of_le hj], many⟩
    have hits := hh _ hmem
    let bad := W ∪ rootBad ∪ nb F z S
    have hbads : bad.card < b^64 := by
      have := Finset.card_union_le W rootBad
      have := Finset.card_union_le (W ∪ rootBad) (nb F z S)
      have := (card_nb_le_deg F z S).trans_lt (hdeg z hz hzw)
      have := hmono 60 62 (by decide)
      have := coeff_pow (k := 62) (j := 64) hb' (by omega : 3 ≤ b) (by decide)
      dsimp [bad]; omega
    obtain ⟨w, hw, hwb⟩ := Finset.exists_mem_notMem_of_card_lt_card (hbads.trans_le hits)
    obtain ⟨hwu, hwN⟩ := Finset.mem_inter.mp hw
    obtain ⟨hwl, he⟩ := Finset.mem_filter.mp hwN
    simp only [bad, Finset.mem_union, not_or] at hwb
    refine ⟨w, hwl, Finset.mem_sdiff.mpr ⟨hwu, hwb.1.1⟩, hwb.1.2, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨he, w, hwu, Sym2.mem_mk_right ..⟩
    · exact fun heF ↦ hwb.2 (Finset.mem_filter.mpr ⟨hU hwu, heF⟩)
  have adj {z w : ℕ} (he : s(z,w) ∈ atV E U \ F) : Full.Adj z w := by
    exact fun eqn ↦ hv.2 _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1 (Sym2.mk_isDiag_iff.mpr eqn)
  have descend (j : ℕ) (hj : j ≤ m) (z : ℕ) (hz : z ∈ level b S E x j)
      (hzw : z ∈ U \ W) (hzx : z ∉ rootBad) :
      ∃ p : Full.Walk z x, p.length ≤ j+1 ∧ (∀ e ∈ p.edges, e ∈ atV E U \ F) ∧
        ∀ v ∈ p.support, v = x ∨ v ∈ U \ W := by
    induction j generalizing z with
    | zero =>
      obtain ⟨hzS, he⟩ := Finset.mem_filter.mp hz
      have he' : s(z,x) ∈ atV E U \ F := by
        rw [Sym2.eq_swap]; apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_filter.mpr ⟨he, z, (Finset.mem_sdiff.mp hzw).1, Sym2.mem_mk_right ..⟩,
               fun hf ↦ hzx (Finset.mem_filter.mpr ⟨hzS, hf⟩)⟩
      refine ⟨(adj he').toWalk, by simp, ?_, ?_⟩
      · simpa using he'
      · simpa using (show z = x ∨ z ∈ U \ W from Or.inr hzw)
    | succ j ih =>
      rcases Finset.mem_union.mp hz with old | new
      · obtain ⟨p, hp, he, hv⟩ := ih (by omega) z old hzw hzx
        exact ⟨p, by omega, he, hv⟩
      · obtain ⟨hzS, hN⟩ := Finset.mem_filter.mp new
        obtain ⟨w, hwl, hwu, hwr, he⟩ := select z j hzS (Finset.mem_sdiff.mp hzw).2 (by omega) hN
        obtain ⟨p, hp, hes, hvs⟩ := ih (by omega) w hwl hwu hwr
        exact ⟨Walk.cons (adj he) p, by simp; omega, by simpa [Walk.edges_cons] using And.intro he hes,
          by simpa [Walk.support_cons] using And.intro (Or.inr hzw : z = x ∨ _) hvs⟩
  obtain ⟨z, hzl, hzw, hzx, he⟩ := select a m ha haw le_rfl (by rw [hfull]; exact (hmono 90 96 (by decide)).trans (hd a ha))
  obtain ⟨p, hp, hes, hvs⟩ := descend m le_rfl z hzl hzw hzx
  let q := Walk.cons (adj he) p
  refine ⟨q.bypass, q.bypass_isPath, q.length_bypass_le_length.trans ?_, ?_, ?_⟩
  · have := coeff_pow (k := 10) (j := 11) hb' (by omega : 3 ≤ b) (by decide)
    have := pow_pos (by omega : 0 < b) 10; dsimp [m] at hp; dsimp [q]; omega
  · intro f hf; have hf' := q.edges_bypass_subset_edges hf
    exact (List.mem_cons.mp hf').elim (fun eqn ↦ eqn ▸ he) (hes f)
  · intro v hv'; have hvq := q.support_bypass_subset_support hv'
    exact (List.mem_cons.mp hvq).elim Or.inl (fun hvp ↦ Or.inr (hvs v hvp))

end EG.Thin
