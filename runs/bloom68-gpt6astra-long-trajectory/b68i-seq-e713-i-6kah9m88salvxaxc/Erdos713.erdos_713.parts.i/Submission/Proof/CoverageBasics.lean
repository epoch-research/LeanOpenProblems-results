import Submission.Proof.CoreEndpoint
import Submission.Proof.SingleWeakDensity

/-! Actual usable-middle coverage. Every pool is the ENTIRE physical pool;
no role restriction, diagonal thinness, or positive-current-cell restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
namespace Coverage
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

noncomputable def pool (K B : SimpleGraph V) (p A z : V) : Finset V :=
  (K.neighborFinset A ∩ K.neighborFinset z).filter fun c => c ≠ p ∧ ¬ B.Adj p c

theorem mem_pool (K B : SimpleGraph V) (p A z c : V) :
    c ∈ pool K B p A z ↔ K.Adj A c ∧ K.Adj z c ∧ c ≠ p ∧ ¬ B.Adj p c := by
  simp [pool,and_assoc]

def Cell (K B : SimpleGraph V) (p A c z : V) : Prop :=
  K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ c ∈ pool K B p A z

lemma cell_square {K B : SimpleGraph V} {p A c z : V} (h : Cell K B p A c z) :
    IsSquare K (p,A) (z,c) := by
  have hc := (mem_pool K B p A z c).mp h.2.2.2
  exact ⟨h.1.ne,h.2.1.ne,hc.2.2.1.symm,h.2.2.1,hc.1.ne,hc.2.1.ne,
    h.1,hc.2.1,h.2.1,hc.1⟩

noncomputable def middles (K B : SimpleGraph V) (p A : V) : Finset V :=
  (K.neighborFinset p).filter fun z => z ≠ A ∧ (pool K B p A z).Nonempty
theorem mem_middles (K B : SimpleGraph V) (p A z : V) :
    z ∈ middles K B p A ↔ K.Adj p z ∧ z ≠ A ∧ (pool K B p A z).Nonempty := by
  simp [middles]

noncomputable def Qmid (K B : SimpleGraph V) : ℝ :=
  ∑ p : V, ∑ A ∈ K.neighborFinset p, ((middles K B p A).card : ℝ) / K.degree p
noncomputable def Wcov (K B : SimpleGraph V) : ℕ :=
  ∑ p : V, ∑ A ∈ K.neighborFinset p, (middles K B p A).card

lemma Qmid_nonneg (K B : SimpleGraph V) : 0 ≤ Qmid K B := by
  unfold Qmid; positivity

lemma Wcov_le (K B : SimpleGraph V) (M : ℝ) (hM : 0 ≤ M)
    (hdeg : ∀ p, (K.degree p : ℝ) ≤ M) : (Wcov K B : ℝ) ≤ M * Qmid K B := by
  unfold Wcov Qmid
  push_cast
  simp only [mul_sum]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro A hA
  have hd : 0 < (K.degree p : ℝ) := by
    exact_mod_cast (K.degree_pos_iff_exists_adj p).mpr ⟨A,by simpa using hA⟩
  calc
    _ = (K.degree p : ℝ)*((middles K B p A).card / K.degree p) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hdeg p) (by positivity)

/-- Substochastic row, with mass zero for empty pools. -/
noncomputable def kernel (K B : SimpleGraph V) (A z p c : V) : ℝ :=
  if c ∈ pool K B p A z then 1 / (pool K B p A z).card else 0

lemma kernel_nonneg (K B : SimpleGraph V) (A z p c : V) : 0 ≤ kernel K B A z p c := by
  unfold kernel; split_ifs <;> positivity
lemma kernel_le_one (K B : SimpleGraph V) (A z p c : V) : kernel K B A z p c ≤ 1 := by
  unfold kernel
  split_ifs with h
  · have hc : (1 : ℝ) ≤ (pool K B p A z).card := by
      exact_mod_cast (card_pos.mpr ⟨c,h⟩)
    exact (div_le_one (by linarith)).mpr hc
  · norm_num
lemma kernel_row (K B : SimpleGraph V) (A z p : V) :
    (∑ c : V, kernel K B A z p c) = if (pool K B p A z).Nonempty then 1 else 0 := by
  unfold kernel
  by_cases h : (pool K B p A z).Nonempty
  · have hc : ((pool K B p A z).card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr h
    simp only [if_pos h]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    field_simp
  · simp [not_nonempty_iff_eq_empty.mp h]
lemma kernel_row_le (K B : SimpleGraph V) (A z p : V) :
    (∑ c : V, kernel K B A z p c) ≤ 1 := by
  rw [kernel_row]; split_ifs <;> norm_num

/-- Pure finite column cancellation; forbidden degree is local to X. -/
theorem uniform_column (B : SimpleGraph V) (X : Finset V) (h : ℕ)
    (hB : ∀ p ∈ X, (X.filter (B.Adj p)).card ≤ h) (c : V) :
    (∑ p ∈ X, if c ∈ X ∧ c ≠ p ∧ ¬B.Adj p c then
      (1 : ℝ) / (X.filter fun b => b ≠ p ∧ ¬B.Adj p b).card else 0) ≤ h+1 := by
  let C (p : V) := X.filter fun b => b ≠ p ∧ ¬B.Adj p b
  let f (p : V) : ℝ := if c ∈ X ∧ c ≠ p ∧ ¬B.Adj p c then 1/(C p).card else 0
  have h0 (p : V) : 0 ≤ f p := by dsimp [f]; split_ifs <;> positivity
  have h1 (p : V) : f p ≤ 1 := by
    dsimp [f]
    split_ifs with hp
    · have hc : (1 : ℝ) ≤ (C p).card := by
        exact_mod_cast card_pos.mpr ⟨c,mem_filter.mpr ⟨hp.1,hp.2⟩⟩
      exact (div_le_one (by linarith)).mpr hc
    · norm_num
  have hlower (p : V) (hp : p ∈ X) : X.card ≤ (C p).card + (h+1) := by
    have hsub : X ⊆ C p ∪ insert p (X.filter (B.Adj p)) := by
      intro b hb
      by_cases he : b = p
      · exact mem_union_right _ (by simp [he])
      by_cases hbp : B.Adj p b
      · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hb,hbp⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,he,hbp⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hi := card_insert_le p (X.filter (B.Adj p))
    have hb := hB p hp
    omega
  change (∑ p ∈ X, f p) ≤ (h:ℝ)+1
  by_cases hc : c ∈ X
  · have he : (∑ p ∈ X, f p) = ∑ p ∈ X.erase c, f p := by
      symm
      apply sum_subset (erase_subset _ _)
      intro p hp hn
      have hp' : p = c := by simpa [hp] using hn
      subst p
      simp [f]
    rw [he]
    by_cases hm : X.card ≤ h+2
    · calc
        _ ≤ ∑ _p ∈ X.erase c, (1:ℝ) := sum_le_sum (fun p _ => h1 p)
        _ = ((X.erase c).card:ℝ) := by simp
        _ ≤ (h:ℝ)+1 := by
          have hec := card_erase_add_one hc
          exact_mod_cast (show (X.erase c).card ≤ h+1 by omega)
    · let k := X.card-(h+1)
      have hk : 0 < k := by dsimp [k]; omega
      have hkr : (0:ℝ) < k := Nat.cast_pos.mpr hk
      have hpbound (p : V) (hp : p ∈ X.erase c) : f p ≤ 1/(k:ℝ) := by
        have hl : k ≤ (C p).card := by have := hlower p (mem_of_mem_erase hp); dsimp [k]; omega
        dsimp [f]
        split_ifs
        · exact div_le_div₀ (by norm_num) le_rfl hkr (Nat.cast_le.mpr hl)
        · positivity
      have hnum : ((X.erase c).card:ℝ) ≤ ((h:ℝ)+1)*(k:ℝ) := by
        have hec := card_erase_add_one hc
        have he : X.card = k+h+1 := by dsimp [k]; omega
        have hkn : 1 ≤ k := hk
        have hh : h ≤ h*k := Nat.le_mul_of_pos_right h hk
        have hprod : (h+1)*k = h*k+k := by ring
        have hr : (X.erase c).card ≤ (h+1)*k := by omega
        exact_mod_cast hr
      calc
        _ ≤ ∑ _p ∈ X.erase c, 1/(k:ℝ) := sum_le_sum hpbound
        _ = ((X.erase c).card:ℝ)/(k:ℝ) := by simp [div_eq_mul_inv]
        _ ≤ _ := (div_le_iff₀ hkr).mpr hnum
  · have hz (p : V) : f p = 0 := by simp [f,hc]
    simp only [hz,sum_const_zero]; positivity

/-- The h=9 column bound on ALL roots and the ENTIRE uncolored pools. -/
theorem kernel_column (K B : SimpleGraph V) (h9 : SquareCore.LocalNine K B) (A z c : V) :
    (∑ p ∈ K.neighborFinset A ∩ K.neighborFinset z, kernel K B A z p c) ≤ 10 := by
  have hlocal (p : V) (hp : p ∈ K.neighborFinset A ∩ K.neighborFinset z) :
      ((K.neighborFinset A ∩ K.neighborFinset z).filter (B.Adj p)).card ≤ 9 := by
    exact (card_le_card (filter_subset_filter _ (inter_subset_left))).trans
      (h9 A p (by simpa using (mem_inter.mp hp).1))
  have hh := uniform_column B (K.neighborFinset A ∩ K.neighborFinset z) 9 hlocal c
  simpa [kernel,pool,show (9:ℝ)+1 = 10 by norm_num] using hh

end Coverage
