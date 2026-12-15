import Submission.TRData

/-! # Greedy approximation of a vector passing the packet tests -/
noncomputable section
namespace E773.TR
open Filter Finset Minimize

variable [Scale]

/-- Bound packet complexity, squared norm and inverse correlation by one moderate cost. -/
private theorem packet_cost {r : Fam} (hr : Detect 500 (fun i => cut (N i) (r i))) :
    ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, ∃ p : Fn,
      Packet (R i) (N i) 500 (k i) p ∧ normSq (bs (N i)) (N i) p ≤ (k i : ℝ) ^ 2 ∧
      1 ≤ (k i : ℝ) * ‖inn (bs (N i)) (N i) p (r i)‖ := by
  obtain ⟨p,hp,hc⟩ := hr
  rw [pair_cut_left, vc_pair_comm] at hc
  have hn := hp.bdd.ltwo.2
  obtain ⟨b,hb,he⟩ := hp
  obtain ⟨k,hk,hmaj⟩ := mild_majorant ((hb.max hn).max (mild_inv hc))
  obtain ⟨hbn,hi⟩ := max_le_iff.mp ((le_abs_self _).trans hmaj)
  obtain ⟨hb',hn'⟩ := max_le_iff.mp hbn
  have hne : vc (pair p r) ≠ 0 := fun h => hc (by rw [h]; exact tiny_zero)
  have hcorr : 1 ≤ vn k * vc (pair p r) :=
    (inv_mul_cancel₀ hne).symm.le.trans (mul_le_mul_of_nonneg_right hi (vc_nonneg _))
  refine ⟨k,hk,?_⟩
  filter_upwards [he, vle.mp hb', vle.mp hn', vle.mp hcorr] with i hp hb hn hc
  refine ⟨p i,hp.mono_K hb,hn.trans ?_,hc⟩
  rw [sq]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (hp.1.trans hb)

/-- Uniformize over all residuals. Only their cuts enter the hypothesis `Tests`. -/
private theorem uniform_tests {g : Fam} (ht : Tests g) {ε : ℕ → ℝ} (hε : ¬Tiny (val ε)) :
    ∃ K : ℕ → ℝ, Mild (val K) ∧ ∀ᶠ i in U, 1 ≤ K i ∧
      ∀ r : Fn, normSq (bs (N i)) (N i) r ≤ 1 → ε i ^ 2 / 2 ≤ (inn (bs (N i)) (N i) (g i) r).re →
        ∃ p : Fn, Packet (R i) (N i) 500 (K i) p ∧ normSq (bs (N i)) (N i) p ≤ K i ^ 2 ∧
          1 / K i ≤ ‖inn (bs (N i)) (N i) p r‖ := by
  let P (i : ℕ) (r : Fn) (k : ℕ) :=
    normSq (bs (N i)) (N i) r ≤ 1 ∧ ε i ^ 2 / 2 ≤ (inn (bs (N i)) (N i) (g i) r).re →
      ∃ p : Fn, Packet (R i) (N i) 500 k p ∧ normSq (bs (N i)) (N i) p ≤ (k : ℝ) ^ 2 ∧
        1 ≤ (k : ℝ) * ‖inn (bs (N i)) (N i) p r‖
  have hc : ∀ r : Fam, ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, P i (r i) (k i) := by
    intro r
    by_cases hr : ∀ᶠ i in U, normSq (bs (N i)) (N i) (r i) ≤ 1 ∧ ε i ^ 2 / 2 ≤ (pair g r i).re
    · have hrn : sqH r ≤ 1 := vle.mpr (hr.mono fun _ hi => hi.1)
      have hl := Ltwo.cut (mild_one.mono (sqH_nonneg r) hrn)
      have hgr : ¬Tiny (vc (pair g r)) := by
        intro htiny
        have hle : val ε ^ 2 ≤ 2 * vc (pair g r) := by
          to_ev
          filter_upwards [hr] with i hi
          rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
          exact hi.2.trans (Complex.re_le_norm _)
        exact hε (((mild_num 2).mul_tiny htiny).mono (sq_nonneg _) hle).of_pow
      obtain ⟨k,hk,he⟩ := packet_cost (r := r) (ht _ hl (by rwa [pair_cut_right]))
      exact ⟨k,hk,ev_imp.mpr fun _ => he⟩
    · exact ⟨fun _ => 0, by simp only [vn, Nat.cast_zero]; exact mild_zero,
        ev_imp.mpr fun h => (hr h).elim⟩
  obtain ⟨k,hk,he⟩ := uniform_forall (P := P) hc
  let K : ℕ → ℝ := fun i => max (k i : ℝ) 1
  refine ⟨K,hk.max mild_one,?_⟩
  filter_upwards [he] with i hi
  have hK : 1 ≤ K i := le_max_right _ _
  refine ⟨hK, fun r hr hgr => ?_⟩
  obtain ⟨n,hn,h⟩ := hi r
  obtain ⟨p,hp,hpn,hpc⟩ := h ⟨hr,hgr⟩
  have hnK : (n:ℝ) ≤ K i := (Nat.cast_le.mpr hn).trans (le_max_left _ _)
  refine ⟨p,hp.mono_K hnK,hpn.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnK _),?_⟩
  rw [div_le_iff₀ (zero_lt_one.trans_le hK), mul_comm]
  exact hpc.trans (mul_le_mul_of_nonneg_right hnK (norm_nonneg _))

/-- The uniform packet test lets us approximate `g` to any inverse moderate tolerance. -/
theorem approximate {g : Fam} (hg : sqH g = 1) (ht : Tests g) : Approximable g := by
  intro ε hε hε' he
  obtain ⟨K,hK,hunif⟩ := uniform_tests ht he
  have hsum : ∀ᶠ i in U, ∃ (m : ℕ) (p : ℕ → Fn) (w : ℕ → ℂ),
      (m : ℝ) ≤ 4 * (K i / ε i) ^ 4 ∧
      (∀ j ∈ range m, Packet (R i) (N i) 500 (K i) (p j) ∧ ‖w j‖ ≤ K i) ∧
      normSq (bs (N i)) (N i) (g i - ∑ j ∈ range m, w j • p j) ≤ ε i ^ 2 := by
    filter_upwards [veq.mp hg, vlt.mp hε, vle.mp hε', hunif] with i hgi hεi hεi' h
    obtain ⟨m,p,w,hm,hp,herr⟩ := Minimize.exists_greedy_approximation
      (P := Packet (R i) (N i) 500 (K i)) hgi hεi hεi' h.1 h.2
    -- Extend the greedy family by zero, including the case of an empty sum.
    let p' : ℕ → Fn := fun j => if hj : j < m then p ⟨j,hj⟩ else 0
    let w' : ℕ → ℂ := fun j => if hj : j < m then w ⟨j,hj⟩ else 0
    refine ⟨m,p',w',hm,?_,?_⟩
    · intro j hj
      have hj' := mem_range.mp hj
      simp only [p',w',dif_pos hj']
      exact ⟨(hp ⟨j,hj'⟩).1,(hp ⟨j,hj'⟩).2.2.trans h.1⟩
    · rw [sum_range]
      simpa only [p',w',Fin.isLt,dif_pos] using herr
  obtain ⟨m,hm⟩ := ev_ex.mp hsum
  obtain ⟨p,hp⟩ := ev_ex.mp hm
  obtain ⟨w,hw⟩ := ev_ex.mp hp
  let y : Fam := fun i => ∑ j ∈ range (m i), w i j • p i j
  have hmb : vn m ≤ 4 * (val K / val ε) ^ 4 := by
    to_ev
    exact hw.mono fun _ h => h.1
  have hmm := ((mild_num 4).mul ((hK.div he).pow 4)).mono (vn_nonneg _) hmb
  exact ⟨y,⟨m,K,p,w,hmm,hK,hw.mono fun _ h => ⟨h.2.1,rfl⟩⟩,
    vle.mpr (hw.mono fun _ h => h.2.2)⟩

end E773.TR
