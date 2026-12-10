import Submission.Proof.CoverageBasics
import Submission.Proof.SingleWeakDensity

/-! Actual usable-middle coverage. Every pool is the ENTIRE physical pool;
no role restriction, diagonal thinness, or positive-current-cell restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

/-- Actual ambient common roots, including every physical row. -/
noncomputable def X (G : SimpleGraph V) (A z : V) : Finset V :=
  G.neighborFinset A ∩ G.neighborFinset z

/-- Active-centre candidates. Only the centre-to-OUTER edge is active. -/
noncomputable def Y (T G : SimpleGraph V) (A z : V) : Finset V :=
  T.neighborFinset A ∩ G.neighborFinset z

/-- The gate is tested on the uncolored entire pools, before roles. -/
def Admissible (T G : SimpleGraph V) (A z : V) : Prop :=
  (X G A z).card ≤ 80 ∨ (X G A z).card ≤ 4*(Y T G A z).card

noncomputable def pool (T G B : SimpleGraph V) (p A z : V) : Finset V :=
  if Admissible T G A z then
    (Y T G A z).filter fun c => c ≠ p ∧ ¬ B.Adj p c
  else ∅

lemma mem_pool_iff (T G B : SimpleGraph V) (p A z c : V) :
    c ∈ pool T G B p A z ↔
      Admissible T G A z ∧ T.Adj A c ∧ G.Adj z c ∧ c ≠ p ∧ ¬ B.Adj p c := by
  by_cases h : Admissible T G A z <;> simp [pool,h,Y,and_assoc]

lemma pool_data (T G B : SimpleGraph V) (hTG : T ≤ G) (p A z c : V)
    (h : c ∈ pool T G B p A z) :
    G.Adj A c ∧ G.Adj z c ∧ c ≠ p ∧ ¬ B.Adj p c := by
  have hc := (mem_pool_iff T G B p A z c).mp h
  exact ⟨hTG hc.2.1,hc.2.2⟩

lemma pool_active (T G B : SimpleGraph V) (p A z c : V)
    (h : c ∈ pool T G B p A z) : T.Adj c A :=
  ((mem_pool_iff T G B p A z c).mp h).2.1.symm

def Cell (T G B : SimpleGraph V) (p A c z : V) : Prop :=
  G.Adj p A ∧ G.Adj p z ∧ A ≠ z ∧ c ∈ pool T G B p A z

lemma cell_square {T G B : SimpleGraph V} (hTG : T ≤ G) {p A c z : V}
    (h : Cell T G B p A c z) : IsSquare G (p,A) (z,c) := by
  have hc := pool_data T G B hTG p A z c h.2.2.2
  exact ⟨h.1.ne,h.2.1.ne,hc.2.2.1.symm,h.2.2.1,hc.1.ne,hc.2.1.ne,
    h.1,hc.2.1,h.2.1,hc.1⟩

lemma cell_active {T G B : SimpleGraph V} {p A c z : V}
    (h : Cell T G B p A c z) : T.Adj c A :=
  pool_active T G B p A z c h.2.2.2

noncomputable def Mstar (T K B : SimpleGraph V) (p A : V) : Finset V :=
  (K.neighborFinset p).filter fun z => z ≠ A ∧ (pool T K B p A z).Nonempty
theorem mem_Mstar (T K B : SimpleGraph V) (p A z : V) :
    z ∈ Mstar T K B p A ↔ K.Adj p z ∧ z ≠ A ∧ (pool T K B p A z).Nonempty := by
  simp [Mstar]

noncomputable def Qstar (T K B : SimpleGraph V) : ℝ :=
  ∑ p : V, ∑ A ∈ K.neighborFinset p, ((Mstar T K B p A).card : ℝ) / K.degree p
noncomputable def Wstar (T K B : SimpleGraph V) : ℕ :=
  ∑ p : V, ∑ A ∈ K.neighborFinset p, (Mstar T K B p A).card

lemma Qstar_nonneg (T K B : SimpleGraph V) : 0 ≤ Qstar T K B := by
  unfold Qstar; positivity

lemma Wstar_le (T K B : SimpleGraph V) (M : ℝ) (hM : 0 ≤ M)
    (hdeg : ∀ p, (K.degree p : ℝ) ≤ M) : (Wstar T K B : ℝ) ≤ M * Qstar T K B := by
  unfold Wstar Qstar
  push_cast
  simp only [mul_sum]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro A hA
  have hd : 0 < (K.degree p : ℝ) := by
    exact_mod_cast (K.degree_pos_iff_exists_adj p).mpr ⟨A,by simpa using hA⟩
  calc
    _ = (K.degree p : ℝ)*((Mstar T K B p A).card / K.degree p) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hdeg p) (by positivity)

/-- Substochastic row, with mass zero for empty pools. -/
noncomputable def kernel (T K B : SimpleGraph V) (A z p c : V) : ℝ :=
  if c ∈ pool T K B p A z then 1 / (pool T K B p A z).card else 0

lemma kernel_nonneg (T K B : SimpleGraph V) (A z p c : V) : 0 ≤ kernel T K B A z p c := by
  unfold kernel; split_ifs <;> positivity
lemma kernel_le_one (T K B : SimpleGraph V) (A z p c : V) : kernel T K B A z p c ≤ 1 := by
  unfold kernel
  split_ifs with h
  · have hc : (1 : ℝ) ≤ (pool T K B p A z).card := by
      exact_mod_cast (card_pos.mpr ⟨c,h⟩)
    exact (div_le_one (by linarith)).mpr hc
  · norm_num
lemma kernel_row (T K B : SimpleGraph V) (A z p : V) :
    (∑ c : V, kernel T K B A z p c) = if (pool T K B p A z).Nonempty then 1 else 0 := by
  unfold kernel
  by_cases h : (pool T K B p A z).Nonempty
  · have hc : ((pool T K B p A z).card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr h
    simp only [if_pos h]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    field_simp
  · simp [not_nonempty_iff_eq_empty.mp h]
lemma kernel_row_le (T K B : SimpleGraph V) (A z p : V) :
    (∑ c : V, kernel T K B A z p c) ≤ 1 := by
  rw [kernel_row]; split_ifs <;> norm_num

/-- Rectangular whole-pool cancellation. Rows are ALL X, not only Y.
The local deletion budget is ten; the large-pool gate gives a denominator
strictly above |X|/8. No role restriction occurs in this lemma. -/
theorem uniform_gated_column (B : SimpleGraph V) (X Y : Finset V)
    (hB : ∀ p ∈ X, (Y.filter (B.Adj p)).card ≤ 9) (c : V) :
    (∑ p ∈ X, if (X.card ≤ 80 ∨ X.card ≤ 4*Y.card) ∧ c ∈ Y ∧ c ≠ p ∧ ¬ B.Adj p c then
      (1 : ℝ) / (Y.filter fun b => b ≠ p ∧ ¬ B.Adj p b).card else 0) ≤ 80 := by
  let C (p : V) := Y.filter fun b => b ≠ p ∧ ¬ B.Adj p b
  let f (p : V) : ℝ := if (X.card ≤ 80 ∨ X.card ≤ 4*Y.card) ∧ c ∈ Y ∧ c ≠ p ∧ ¬ B.Adj p c then
    1/(C p).card else 0
  change (∑ p ∈ X, f p) ≤ 80
  have h1 (p : V) : f p ≤ 1 := by
    dsimp [f]
    split_ifs with hp
    · have hc : (1:ℝ) ≤ (C p).card := by
        exact_mod_cast card_pos.mpr ⟨c,mem_filter.mpr ⟨hp.2.1,hp.2.2⟩⟩
      exact (div_le_one (by linarith)).mpr hc
    · norm_num
  by_cases hsmall : X.card ≤ 80
  · calc
      _ ≤ ∑ _p ∈ X, (1:ℝ) := sum_le_sum (fun p _ => h1 p)
      _ = (X.card:ℝ) := by simp
      _ ≤ 80 := by exact_mod_cast hsmall
  by_cases hgate : X.card ≤ 4*Y.card
  · have hX : (0:ℝ) < X.card := by exact_mod_cast (show 0 < X.card by omega)
    have hlower (p : V) (hp : p ∈ X) : (X.card:ℝ)/8 < (C p).card := by
      have hsub : Y ⊆ C p ∪ insert p (Y.filter (B.Adj p)) := by
        intro b hb
        by_cases he : b=p
        · exact mem_union_right _ (by simp [he])
        by_cases hbp : B.Adj p b
        · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hb,hbp⟩))
        · exact mem_union_left _ (mem_filter.mpr ⟨hb,he,hbp⟩)
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      have hi := card_insert_le p (Y.filter (B.Adj p))
      have hb := hB p hp
      have hnat : X.card < 8*(C p).card := by omega
      have hreal : (X.card:ℝ) < 8*(C p).card := by exact_mod_cast hnat
      exact (div_lt_iff₀ (by norm_num : (0:ℝ)<8)).mpr (by nlinarith)
    have hf (p : V) (hp : p ∈ X) : f p ≤ 8/(X.card:ℝ) := by
      dsimp [f]
      split_ifs
      · have hh := one_div_le_one_div_of_le (show 0 < (X.card:ℝ)/8 by positivity) (hlower p hp).le
        simpa only [one_div_div] using hh
      · positivity
    calc
      _ ≤ ∑ _p ∈ X, 8/(X.card:ℝ) := sum_le_sum hf
      _ = 8 := by simp only [sum_const,nsmul_eq_mul]; field_simp
      _ ≤ 80 := by norm_num
  · have hz (p : V) : f p = 0 := by simp [f,hsmall,hgate]
    simp only [hz,sum_const_zero]; norm_num

/-- Column 80 on the entire uncolored Y-complement, with every row p∈X. -/
theorem kernel_column (T K B : SimpleGraph V) (hTK : T ≤ K)
    (h9 : SquareCore.LocalNine K B) (A z c : V) :
    (∑ p ∈ K.neighborFinset A ∩ K.neighborFinset z, kernel T K B A z p c) ≤ 80 := by
  have hlocal (p : V) (hp : p ∈ X K A z) :
      ((Y T K A z).filter (B.Adj p)).card ≤ 9 := by
    apply (card_le_card (filter_subset_filter _ (show Y T K A z ⊆ K.neighborFinset A from ?_))).trans
      (h9 A p (by simpa only [X,mem_inter,SimpleGraph.mem_neighborFinset] using (mem_inter.mp hp).1))
    intro b hb
    exact (K.mem_neighborFinset A b).mpr (hTK ((T.mem_neighborFinset A b).mp (mem_inter.mp hb).1))
  have hh := uniform_gated_column B (X K A z) (Y T K A z) hlocal c
  convert hh using 1
  apply sum_congr rfl
  intro p hp
  by_cases h : Admissible T K A z
  · have hg : (X K A z).card ≤ 80 ∨ (X K A z).card ≤ 4*(Y T K A z).card := h
    simp [kernel,pool,h,hg]
  · have hg : ¬((X K A z).card ≤ 80 ∨ (X K A z).card ≤ 4*(Y T K A z).card) := h
    simp [kernel,pool,h,hg]

end MixedCoverage
