import Submission.Finite
/-! # Rich maximal null spaces: list size and total occupancy -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}

open scoped Classical in
/-- Charge repeated elements of a finite union to pairs of distinct indices. -/
private lemma sum_count_overlap {E J : Type} (f : E → Finset J) (T : Finset E)
    {r : ℝ} (hr : 0 ≤ r)
    (ho : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → count (f i ∩ f j) ≤ r) :
    (∑ i ∈ T, count (f i)) ≤ count (T.biUnion f) + count T ^ 2 * r := by
  induction T using Finset.induction_on with
  | empty => simp [count]
  | @insert i T hi ih =>
    have hs := subset_insert i T
    have hrec := ih (fun j hj k hk => ho j (hs hj) k (hs hk))
    have hI : count (f i ∩ T.biUnion f) ≤ count T * r := by
      rw [inter_biUnion, ← cnt_sum]
      exact (cnt_biUnion _ _).trans (sum_le_sum fun j hj =>
        ho i (mem_insert_self _ _) j (hs hj) (ne_of_mem_of_not_mem hj hi).symm)
    have hu : count (f i ∪ T.biUnion f) =
        count (f i) + count (T.biUnion f) - count (f i ∩ T.biUnion f) := cast_card_union
    have hc : count (insert i T) = count T + 1 := by simp [count, hi]
    rw [sum_insert hi, biUnion_insert, hu, hc]
    linarith only [hrec, hI, hr, mul_nonneg (cnt0 T) hr]

private lemma small_pop_sum (hA : Reg Q d a L A) (hc : count T ≤ 2 * L)
    (ho : ∀ M ∈ T, ∀ N ∈ T, M ≠ N → pop A (M ⊓ N) * L^2 ≤ 2 * L^a) :
    (∑ M ∈ T, pop A M) ≤ 9 * L^a := by
  classical
  have hL := hA.Lpos
  have hu : count (T.biUnion (occupants A)) ≤ L^a := by
    refine le_trans (cnt_mono ?_) hA.size
    exact biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hi : ∀ M ∈ T, ∀ N ∈ T, M ≠ N →
      count (occupants A M ∩ occupants A N) ≤ 2 * L^a / L^2 := by
    intro M hM N hN hne
    have he : occupants A M ∩ occupants A N = occupants A (M ⊓ N) := by
      ext X
      simp only [mem_inter, mem_occupants, le_inf_iff]
      tauto
    rw [he]
    exact (le_div_iff₀ (by positivity)).mpr (ho M hM N hN hne)
  calc
    _ ≤ count (T.biUnion (occupants A)) + count T ^ 2 * (2 * L^a / L^2) :=
      sum_count_overlap (occupants A) T (by positivity) hi
    _ ≤ L^a + (2 * L)^2 * (2 * L^a / L^2) :=
      add_le_add hu (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cnt0 T) hc _) (by positivity))
    _ = 9 * L^a := by field_simp; ring

private lemma rich_one_color (hA : Reg Q d a L A) (S : Set (P I))
    (hr : ∀ M ∈ S, Rich a L A M)
    (ho : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → pop A (M ⊓ N) * L^2 ≤ 2 * L^a) :
    ∃ T : Family I, (∀ M, M ∈ T ↔ M ∈ S) ∧
      count T ≤ 2 * L ∧ (∑ M ∈ T, pop A M) ≤ 9 * L^a := by
  have hL := hA.Lpos
  have hsum (T : Family I) (hT : ↑T ⊆ S) (hc : count T ≤ 2 * L) :
      (∑ M ∈ T, pop A M) ≤ 9 * L^a :=
    small_pop_sum hA hc (fun M hM N hN => ho M (hT hM) N (hT hN))
  have hceil : (⌈L⌉₊ : ℝ) ≤ 2 * L := by
    linarith only [hA.one, Nat.ceil_lt_add_one hL.le]
  -- At exactly ⌈L⌉₊ planes, richness forces a larger sum than the overlap bound.
  have hno (T : Family I) (hT : ↑T ⊆ S) (hc : T.card = ⌈L⌉₊) : False := by
    have hcnt : count T = (⌈L⌉₊ : ℝ) := by rw [count, hc]
    have hupper := hsum T hT (hcnt.le.trans hceil)
    have hlower : 10 * L^a ≤ ∑ M ∈ T, pop A M := by
      calc
        _ = L * (10 * L^(a-1)) := by
          rw [mul_left_comm L, mul_pow_sub_one (Nat.ne_of_gt hA.pos)]
        _ ≤ count T * (10 * L^(a-1)) :=
          mul_le_mul_of_nonneg_right ((Nat.le_ceil L).trans hcnt.ge) (by positivity)
        _ = ∑ _M ∈ T, 10 * L^(a-1) := (cnt_sum T _).symm
        _ ≤ _ := sum_le_sum fun M hM => le_of_lt (hr M (hT hM))
    linarith only [hupper, hlower, pow_pos hL a]
  have hfin : S.Finite := by
    by_contra hn
    obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hn ⌈L⌉₊
    exact hno T hT hc
  have hsub : ↑hfin.toFinset ⊆ S := hfin.coe_toFinset.subset
  have hlt : hfin.toFinset.card < ⌈L⌉₊ := by
    by_contra! he
    obtain ⟨U, hU, hu⟩ := Finset.exists_subset_card_eq he
    exact hno U (fun _ hx => hsub (hU hx)) hu
  have hc : count hfin.toFinset ≤ 2 * L := (Nat.cast_le.mpr hlt.le).trans hceil
  exact ⟨hfin.toFinset, fun _ => hfin.mem_toFinset, hc, hsum _ hsub hc⟩

/-- A list of high occupancy planes and the total labels charged to it. -/
lemma rich_list (hA : Reg Q d a L A)
    (col : ∃ f : P I → Bool, ∀ M N : P I, MaxIso Q d M → MaxIso Q d N → f M = f N →
      M ≠ N → finrank ℝ (M ⊓ N : P I) + 2 ≤ d+1)
    (ov : ∀ M N : P I, MaxIso Q d M → MaxIso Q d N →
      finrank ℝ (M ⊓ N : P I) + 2 ≤ d+1 → pop A (M ⊓ N) * L^2 ≤ 2 * L^a) :
    ∃ T : Family I, (∀ M, M ∈ T ↔ MaxIso Q d M ∧ Rich a L A M) ∧
      count T ≤ 4*L ∧ (∑ M ∈ T, pop A M) ≤ 20 * L^a := by
  obtain ⟨f, hf⟩ := col
  have hcolor (c : Bool) : ∃ T : Family I,
      (∀ M, M ∈ T ↔ MaxIso Q d M ∧ Rich a L A M ∧ f M = c) ∧
      count T ≤ 2 * L ∧ (∑ M ∈ T, pop A M) ≤ 9 * L^a := by
    refine rich_one_color hA {M | MaxIso Q d M ∧ Rich a L A M ∧ f M = c}
      (fun _ h => h.2.1) ?_
    intro M hM N hN hne
    exact ov M N hM.1 hN.1 (hf M N hM.1 hN.1 (hM.2.2.trans hN.2.2.symm) hne)
  obtain ⟨U, hU, hcU, hsU⟩ := hcolor true
  obtain ⟨V, hV, hcV, hsV⟩ := hcolor false
  refine ⟨U ∪ V, ?_, ?_, ?_⟩
  · intro M
    rw [mem_union, hU, hV]
    cases f M <;> simp
  · exact (cnt_union U V).trans (by linarith only [hcU, hcV])
  · have hd : Disjoint U V := by
      refine disjoint_left.mpr fun M hu hv => ?_
      have he : true = false := ((hU M).mp hu).2.2.symm.trans ((hV M).mp hv).2.2
      cases he
    rw [sum_union hd]
    linarith only [hsU, hsV, pow_pos hA.Lpos a]

end Erdos1083.Inc
