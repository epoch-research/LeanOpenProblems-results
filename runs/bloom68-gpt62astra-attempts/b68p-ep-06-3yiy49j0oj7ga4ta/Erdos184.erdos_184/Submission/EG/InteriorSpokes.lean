import Submission.EG.DenseDefs
import Submission.EG.RouterColor

/-! # Bounded-load spoke reservations

In each colour, add the hubs one at a time. A hub takes four distinct
neighbours below the receiver cap. If fewer than four were available, the
saturated neighbours alone would already have more than the total load.
-/
namespace EG.Interior
open Filter

/-- Hubs whose reservation includes `x`. -/
def receivers (H : Finset ℕ) (r : ℕ → Finset ℕ) (x : ℕ) := H.filter fun z => x ∈ r z

structure Rows (H : Finset ℕ) (C : ℕ → Finset ℕ) (k : ℕ) (r : ℕ → Finset ℕ) : Prop where
  sub : ∀ z ∈ H, r z ⊆ C z
  four : ∀ z ∈ H, (r z).card = 4
  load : ∀ x, (receivers H r x).card ≤ k

private lemma total_receipts (W H : Finset ℕ) (r : ℕ → Finset ℕ)
    (hr : ∀ z ∈ H, (r z).card = 4) : ∑ x ∈ W, (receivers H r x).card ≤ 4 * H.card := by
  calc
    _ = ∑ z ∈ H, (W.filter fun x => x ∈ r z).card := by
      simp only [receivers, Finset.card_filter]; rw [Finset.sum_comm]
    _ ≤ ∑ _ ∈ H, 4 := Finset.sum_le_sum fun z hz => by
      rw [← hr z hz]; exact Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
    _ = _ := by simp [Nat.mul_comm]

theorem reserve_rows {H : Finset ℕ} {C : ℕ → Finset ℕ} {N k : ℕ} (hN : H.card ≤ N)
    (hroom : ∀ z ∈ H, 4 * N < ((C z).card - 3) * k) : ∃ r, Rows H C k r := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, ⟨by simp, by simp, by simp [receivers]⟩⟩
  | @insert a T ha ih =>
    have hTN := (Finset.card_le_card (Finset.subset_insert a T)).trans hN
    obtain ⟨r,hr⟩ := ih hTN (fun z hz => hroom z (Finset.mem_insert_of_mem hz))
    let good := (C a).filter fun x => (receivers T r x).card < k
    let full := (C a).filter fun x => ¬ (receivers T r x).card < k
    have count : good.card + full.card = (C a).card := Finset.card_filter_add_card_filter_not _
    have enough : 4 ≤ good.card := by
      by_contra! hsmall
      have hfull : (C a).card - 3 ≤ full.card := by omega
      have hcharge : full.card * k ≤ 4 * T.card := calc
        _ = ∑ _ ∈ full, k := by simp
        _ ≤ ∑ x ∈ full, (receivers T r x).card := Finset.sum_le_sum fun x hx =>
          le_of_not_gt (Finset.mem_filter.mp hx).2
        _ ≤ _ := total_receipts full T r hr.four
      have := (Nat.mul_le_mul_right k hfull).trans (hcharge.trans (Nat.mul_le_mul_left 4 hTN))
      exact (not_lt_of_ge this) (hroom a (Finset.mem_insert_self ..))
    obtain ⟨s,hs,hsc⟩ := Finset.exists_subset_card_eq enough
    let r' (z : ℕ) := if z = a then s else r z
    have keep {z} (hz : z ∈ T) : r' z = r z := by
      have hn : z ≠ a := fun he => ha (he ▸ hz)
      simp [r', hn]
    refine ⟨r', ⟨?_, ?_, ?_⟩⟩
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa [r'] using hs.trans (Finset.filter_subset ..)
      · rw [keep hz]; exact hr.sub _ hz
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa [r'] using hsc
      · rw [keep hz]; exact hr.four _ hz
    · intro x
      have ht : receivers T r' x = receivers T r x := Finset.filter_congr fun z hz => by rw [keep hz]
      have hnot : a ∉ receivers T r x := fun h => ha (Finset.mem_filter.mp h).1
      change ((insert a T).filter fun z => x ∈ r' z).card ≤ k
      rw [Finset.filter_insert, show r' a = s by simp [r'],
        show T.filter (fun z => x ∈ r' z) = receivers T r x from ht]
      split_ifs with hx
      · rw [Finset.card_insert_of_notMem hnot]
        exact Nat.succ_le_of_lt (Finset.mem_filter.mp (hs hx)).2
      · exact hr.load x

noncomputable def receiverCap (N : ℕ) : ℕ := ⌈60 * pw N 600⌉₊

structure Margins (N : ℕ) : Prop where
  room : ∀ n : ℕ, pw N 400 / 6 ≤ (n : ℝ) → 4 * N < (n - 3) * receiverCap N
  load : ((3 * (2 + 2 * receiverCap N) : ℕ) : ℝ) ≤ pw N 700

private lemma tendsto_pw {a : ℕ} (ha : 0 < a) : Tendsto (fun N : ℕ => pw N a) atTop atTop :=
  (tendsto_rpow_atTop (div_pos (Nat.cast_pos.mpr ha) (by norm_num : (0:ℝ) < 1000))).comp
    tendsto_natCast_atTop_atTop

theorem eventually_margins : ∀ᶠ N : ℕ in atTop, Margins N := by
  filter_upwards [(tendsto_pw (a := 400) (by decide)).eventually_ge_atTop 36,
    (tendsto_pw (a := 100) (by decide)).eventually_ge_atTop 400,
    eventually_ge_atTop (1 : ℕ)] with N h400 h100 hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h1
  have one : 1 ≤ pw N 600 := Real.one_le_rpow h1 (by norm_num : 0 ≤ (600:ℝ)/1000)
  have mul (a b : ℕ) : pw N a * pw N b = pw N (a+b) := by
    unfold pw; rw [← Real.rpow_add hp, Nat.cast_add, add_div]
  have prod : pw N 400 * pw N 600 = (N : ℝ) := (mul 400 600).trans (by norm_num [pw])
  have hc : 60 * pw N 600 ≤ (receiverCap N : ℝ) := Nat.le_ceil _
  have hc' : (receiverCap N : ℝ) < 60 * pw N 600 + 1 := Nat.ceil_lt_add_one (by linarith only [one])
  refine ⟨?_, ?_⟩
  · intro n hlarge
    have h3 : 3 ≤ n := by exact_mod_cast (show (3:ℝ) ≤ n by linarith)
    have hlow : pw N 400 / 12 ≤ ((n-3:ℕ):ℝ) := by rw [Nat.cast_sub h3]; norm_num; linarith
    have h := mul_le_mul hlow hc (by linarith only [one]) (Nat.cast_nonneg _)
    have he : pw N 400 / 12 * (60 * pw N 600) = 5 * (N:ℝ) := by rw [← prod]; ring
    rw [he] at h
    exact_mod_cast (show 4*(N:ℝ) < ((n-3:ℕ):ℝ) * (receiverCap N:ℝ) by linarith only [h,hp])
  · have hslack := mul_le_mul_of_nonneg_right h100 (zero_le_one.trans one)
    rw [mul 100 600] at hslack
    push_cast; linarith only [hslack,hc',one]

def candidates (E : Edges ℕ) (U : Finset ℕ) (col : ℕ → Fin 3) (i : Fin 3) (z : ℕ) :=
  (adjIn E z U).filter fun x => col x = i

theorem exists_spokes {N : ℕ} (hm : Margins N) {H U : Finset ℕ} {E : Edges ℕ} {col : ℕ → Fin 3}
    (hN : H.card ≤ N) (hd : ∀ z ∈ H, pw N 400 ≤ ((adjIn E z U).card : ℝ))
    (hc : ∀ z ∈ H, ColorBalanced col (adjIn E z U)) (i : Fin 3) :
    ∃ r, Rows H (candidates E U col i) (receiverCap N) r :=
  reserve_rows hN fun z hz => hm.room _ ((div_le_div_of_nonneg_right (hd z hz) (by norm_num)).trans (hc z hz i))

end EG.Interior
