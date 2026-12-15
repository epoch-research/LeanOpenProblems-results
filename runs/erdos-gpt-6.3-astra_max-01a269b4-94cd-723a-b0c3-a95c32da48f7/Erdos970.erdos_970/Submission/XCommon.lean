import Submission.ShellDef

/-! # The common subtree for a rectangle of primes -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset

/-- In each member of the rectangle, both the residual length and the cutoff
are at least those in the common tree. At its root, the larger cutoff `s` is
still live by the upper bound on `2*S` in the layout. -/
private lemma common_node {X R S : ℝ} {b : Bool} {d z r s : ℕ}
    (h : Layout X R S) (hn : Node (width X R S) b d z) (hz : z ≤ ⌊S⌋₊)
    (hr : r ∈ block R) (hs : s ∈ block S) :
    Node X b (r*s*d) (if d = 1 then s else z) ∧
    log (width X R S / d) ≤ log (X / ((r*s*d : ℕ) : ℝ)) ∧
    kids b (log (width X R S / d)) z ⊆
      kids b (log (X / ((r*s*d : ℕ) : ℝ))) (if d = 1 then s else z) := by
  obtain ⟨hrp, hrlo, hrhi⟩ := mem_pr.mp hr
  obtain ⟨hsp, hslo, hshi⟩ := mem_pr.mp hs
  have hsr : s < r := Nat.cast_lt (α := ℝ) |>.mp ((hshi.trans_lt h.hr).trans hrlo)
  have hzs : z < s := by
    have hzS := (Nat.le_floor_iff (by linarith only [h.hs] : 0 ≤ S)).mp hz
    exact Nat.cast_lt (α := ℝ) |>.mp (hzS.trans_lt hslo)
  have hpos := Nat.mul_pos (Nat.mul_pos hrp.pos hsp.pos) hn.pos
  have hlog : log (width X R S / d) ≤ log (X / ((r*s*d : ℕ) : ℝ)) := by
    apply log_le_log (div_pos h.hy (Nat.cast_pos.mpr hn.pos))
    rw [width, div_div]
    refine div_le_div_of_nonneg_left h.hx.le (Nat.cast_pos.mpr hpos) ?_
    rw [Nat.cast_mul, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg d)
    calc
      (r:ℝ) * s ≤ (2*R) * (2*S) :=
        mul_le_mul hrhi hshi (Nat.cast_nonneg s) ((Nat.cast_nonneg r).trans hrhi)
      _ = 4*R*S := by ring
  let w := if d = 1 then s else z
  have hw : z ≤ w ∧ w ≤ s ∧ Rough d w ∧ Live b (log (X / ((r*s*d : ℕ) : ℝ))) w := by
    unfold w
    split
    · rename_i hd
      have hslog : 2 * log s ≤ log (X / ((r*s*d : ℕ) : ℝ)) := by
        apply le_trans _ hlog
        rw [hd, Nat.cast_one, div_one]
        exact (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hsp.pos) hshi)
          (by norm_num)).trans h.hsmax
      have hls : 0 < log s := Real.log_pos (by exact_mod_cast hsp.one_lt)
      exact ⟨hzs.le, le_rfl, by rw [hd]; exact rough_one s,
        ⟨hsp.two_le, by linarith only [hls, hslog], fun _ ↦ hslog⟩⟩
    · exact ⟨le_rfl, hzs.le, hn.rough,
        ⟨hn.live.hz, hn.live.hu.trans hlog, fun hb ↦ (hn.live.he hb).trans hlog⟩⟩
  obtain ⟨hzw, hws, hrough, hlive⟩ := hw
  refine ⟨⟨hpos, ?_, hlive⟩, hlog, ?_⟩
  · intro q hq
    obtain ⟨hqw, hqp⟩ := Nat.mem_primesBelow.mp hq
    have hqs := hqw.trans_le hws
    rw [hqp.dvd_mul, hqp.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr
      ⟨fun hq' ↦ (hqs.trans hsr).ne ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp hq'),
       fun hq' ↦ hqs.ne ((Nat.prime_dvd_prime_iff_eq hqp hsp).mp hq')⟩, hrough q hq⟩
  · intro p hp
    obtain ⟨hpz, hpp, hb⟩ := mem_kids.mp hp
    exact mem_kids.mpr ⟨hpz.trans_le hzw, hpp, hb.imp_right (fun ht ↦ ht.trans hlog)⟩

/-- Sum the individual bank inequalities after restricting to the common
children. The omitted children have nonnegative balances. -/
theorem common : Common := by
  intro X R S K L a G h hG hKL
  constructor
  · intro b d z
    unfold rectangle
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hG.nonneg _ _ _
  · intro b d z hn hz hL
    calc
      _ = ∑ p ∈ kids b (log (width X R S / d)) z,
            ∑ r ∈ block R, ∑ s ∈ block S, G (!b) (r*s*d*p) p := by
        refine sum_congr rfl fun p hp ↦ ?_
        rw [rect_child (mem_kids.mp hp).2.1]
        simp only [Nat.mul_assoc]
      _ ≤ _ := by
        rw [sum_comm]
        unfold rectangle
        refine sum_le_sum fun r hr ↦ ?_
        rw [sum_comm]
        refine sum_le_sum fun s hs ↦ ?_
        obtain ⟨hn', hlog, hsub⟩ := common_node h hn hz hr hs
        refine le_trans ?_ (hG.step b _ _ hn' ((hKL.trans hL).trans hlog))
        exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hG.nonneg _ _ _

end E970.Tree
