import Submission.RollCount18

/-! # Width-only reduction of remote tests -/

namespace Erdos66.Roll.Model
open Finset

variable (M : Model)

lemma four_N_le_N_succ_farFamily (hl : Monotone M.left) (t : ℕ) : 4 * M.N t ≤ M.N (t+1) := by
  calc
    _ = (M.U t * 4) * M.L t := by unfold N; ac_rfl
    _ ≤ (M.U t * M.rad t) * M.L (t+1) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (M.rad_four_le _)) (M.L_mono hl (Nat.le_succ _))
    _ = M.N (t+1) := rfl

lemma remote_separation (hl : Monotone M.left) {n v : ℕ} (hv : 0 < v) (hn : M.N v ≤ n) :
    2 * M.N (v-1) ≤ n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  simpa using le_trans (show 2 * M.N u ≤ M.N (u+1) by
    have := M.four_N_le_N_succ_farFamily hl u; omega) hn

abbrev receivers (v : ℕ) : Finset ℕ := {v-1,v}

def midFamily (v d : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico (v-2*d-1) (v-1)) ×ˢ receivers v).filter fun rs ↦ M.L rs.2 < M.N (rs.1+1)

lemma mem_midFamily {v d r s : ℕ} : (r,s) ∈ M.midFamily v d ↔
    (v-2*d-1 ≤ r ∧ r < v-1) ∧ (s = v-1 ∨ s = v) ∧ M.L s < M.N (r+1) := by
  simp [midFamily, receivers, and_assoc]

lemma card_midFamily (v d : ℕ) : (M.midFamily v d).card ≤ 4 * d + 2 := by
  apply (Finset.card_filter_le ..).trans
  rw [card_product, Nat.card_Ico]
  have h := Finset.card_le_two (a:=v-1) (b:=v)
  have hu : v - 1 - (v - 2 * d - 1) ≤ 2*d+1 := by omega
  calc
    _ ≤ (2*d+1)*2 := Nat.mul_le_mul hu h
    _ = 4*d+2 := by omega

def midKeep (n v s a b : ℕ) : Prop := a < M.N (v-1) ∧ M.L s ≤ a ∧ n ≤ 2*b

noncomputable def orientedFar (n v : ℕ) (on : Key → Bool) : ℕ :=
  (M.selectedAt n (fun a _ ↦ a < M.N (v-1)) on).card

noncomputable def orientedTiny (n : ℕ) (on : Key → Bool) : Finset (ℕ × ℕ) :=
  M.selectedAt n (fun a b ↦ a < M.L (M.epoch b)) on

def MidLocal (v d : ℕ) : Prop := ∀ r ≤ v, ∀ s ≤ v, v ≤ s+1 →
  M.L s < M.N (r+1) → v-2*d-1 ≤ r

lemma orientedFar_le_screens (hl : Monotone M.left) (n v d : ℕ) (hv : 0 < v)
    (hn : M.N v ≤ n) (hnext : n < M.N (v+1)) (hloc : M.MidLocal v d) (on : Key → Bool) :
    M.orientedFar n v on ≤
    (M.orientedTiny n on).card +
    ∑ rs ∈ M.midFamily v d, M.onCount rs.1 rs.2 (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)) on := by
  classical
  let F := M.selectedAt n (fun a _ ↦ a < M.N (v-1)) on
  let tiny (e : ℕ × ℕ) := e.1 < M.L (M.epoch e.2)
  let A := F.filter tiny
  let C := F.filter (fun e ↦ ¬tiny e)
  let big (e : ℕ × ℕ) := M.epoch e.2
  let pairEpoch (e : ℕ × ℕ) := (M.epoch e.1, M.epoch e.2)
  have hsep := M.remote_separation hl hv hn
  have hrecv {e : ℕ × ℕ} (he : e ∈ F) : big e ∈ receivers v := by
    obtain ⟨hsum, -, -, hcut⟩ := M.mem_selectedAt_iff.mp he
    exact mem_insert.mpr ((M.epoch_center_choice hl hnext (by omega) (by omega)).imp_right mem_singleton.mpr)
  have htiny : A.card ≤ (M.orientedTiny n on).card := by
    apply card_le_card
    intro e he
    obtain ⟨hf,ht⟩ := mem_filter.mp he
    obtain ⟨hsum,ha,hb,-⟩ := M.mem_selectedAt_iff.mp hf
    exact M.mem_selectedAt_iff.mpr ⟨hsum, ha, hb, ht⟩
  have hmid : C.card ≤ ∑ rs ∈ M.midFamily v d, M.onCount rs.1 rs.2 (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)) on := by
    have hmaps : Set.MapsTo pairEpoch ↑C ↑(M.midFamily v d) := by
      rintro e h
      obtain ⟨hf, hnontiny⟩ := mem_filter.mp h
      have hr := hrecv hf
      obtain ⟨-, ha0, -, hlt⟩ := M.mem_selectedAt_iff.mp hf
      have hN := M.N_epoch_le ((M.mem_selected_iff ..).mp ha0).1
      have hrlt := (M.N_strictMono hl).lt_iff_lt.mp (hN.trans_lt hlt)
      have hrecv' : M.epoch e.2 = v-1 ∨ M.epoch e.2 = v := by simpa [big, receivers] using hr
      have hsle : M.epoch e.2 ≤ v := by omega
      have hfit : M.L (M.epoch e.2) < M.N (M.epoch e.1 + 1) := by
        have hlo : M.L (M.epoch e.2) ≤ e.1 := not_lt.mp hnontiny
        exact hlo.trans_lt (M.lt_N_epoch_succ _)
      exact M.mem_midFamily.mpr ⟨⟨hloc _ (by omega) _ hsle (by omega) hfit, hrlt⟩, hrecv', hfit⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine sum_le_sum (fun rs _ ↦ card_le_card ?_)
    intro e he
    obtain ⟨hC, hrs⟩ := mem_filter.mp he
    obtain ⟨hf, hmid⟩ := mem_filter.mp hC
    obtain ⟨hsum, ha, hb, hcut⟩ := M.mem_selectedAt_iff.mp hf
    obtain ⟨h0, h1, h2⟩ := (M.mem_selected_iff ..).mp ha
    obtain ⟨g0, g1, g2⟩ := (M.mem_selected_iff ..).mp hb
    subst rs
    exact mem_filter.mpr ⟨M.mem_pairs_iff.mpr ⟨hsum, M.N_epoch_le h0, M.lt_N_epoch_succ _, M.N_epoch_le g0,
      M.lt_N_epoch_succ _, h1, g1, hcut, not_lt.mp hmid, by omega⟩, h2, g2⟩
  have htotal : A.card + C.card = F.card := F.card_filter_add_card_filter_not tiny
  change F.card ≤ _
  rw [← htotal]
  exact Nat.add_le_add htiny hmid

lemma orientedFar_le_of_caps (hl : Monotone M.left) (n v d : ℕ) (hv : 0 < v) (hn : M.N v ≤ n)
    (hnext : n < M.N (v+1)) (hloc : M.MidLocal v d) (on : Key → Bool) {T X : ℝ}
    (htiny : ((M.orientedTiny n on).card : ℝ) ≤ T) (hX : 0 ≤ X)
    (hmid : ∀ rs ∈ M.midFamily v d,
      (M.onCount rs.1 rs.2 (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)) on : ℝ) ≤ X) :
    (M.orientedFar n v on : ℝ) ≤ T + (4*(d:ℝ)+2)*X := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (M.orientedFar_le_screens hl n v d hv hn hnext hloc on)
  push_cast at h
  apply h.trans
  apply add_le_add htiny
  calc
    _ ≤ (M.midFamily v d).card • X := sum_le_card_nsmul _ _ _ hmid
    _ ≤ (4*(d:ℝ)+2)*X := by
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hX
      exact_mod_cast M.card_midFamily v d

open scoped Classical in
lemma orientedFar_eq_indices (n v : ℕ) (on : Key → Bool) :
    M.orientedFar n v on = (range (n+1) |>.filter (fun a ↦ a ∈ M.selected on ∧
      n-a ∈ M.selected on ∧ a < M.N (v-1))).card := by
  classical
  simp only [orientedFar, selectedAt, card_filter]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ if a ∈ M.selected on ∧ b ∈ M.selected on ∧ a < M.N (v-1) then 1 else 0) n

end Erdos66.Roll.Model
