import Submission.Star
import Submission.StretchPackets
import Submission.Heavy
import Submission.LightLists
import Submission.Link
import Submission.Regularize

/-! Induction on the denominator using the paired-anchor transfer. -/
namespace T571

/-- Fixed-size packets with a bounded root budget, and the coloring-respecting
upper bound for every number of packets. -/
def RealizedDegree (δ : ℝ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ δ = 1 - (a : ℝ)/b ∧
    ∃ D : ℕ → Diagram, (∀ t, (D t).Simple) ∧ Packets D a b ∧ ∀ t, Upper (D t) δ

theorem realized_zero : RealizedDegree 0 := by
  refine ⟨1, 1, by decide, le_rfl, by norm_num, star_family⟩

theorem realized_step {δ : ℝ} (hδ : RealizedDegree δ) (m : ℕ) :
    RealizedDegree (1 / ((m : ℝ)+2-δ)) := by
  obtain ⟨a,b,ha,hab,he,D,hs,hp,hu⟩ := hδ
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hB : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
  have h0 : 0 ≤ δ := by rw [he]; exact sub_nonneg.mpr ((div_le_one hB).mpr (by exact_mod_cast hab))
  have h1 : δ < 1 := by rw [he]; linarith [div_pos hA hB]
  have ht : 1 < (m : ℝ)+2-δ := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have ht' : 0 < (m : ℝ)+2-δ := zero_lt_one.trans ht
  have hA' : 0 < a+m*b := by omega
  have hab' : a + m*b ≤ a+(m+1)*b := by rw [Nat.add_mul]; omega
  have hB' : (0 : ℝ) < a + ((m:ℝ)+1)*b := by positivity
  refine ⟨a+m*b, a+(m+1)*b, hA', hab', ?_, fun t ↦ stretch (D t) m,
    fun t ↦ stretch_simple _ _ (hs t), stretch_packets D m hp, fun t ↦ ?_⟩
  · push_cast
    field_simp [ne_of_gt ht', hB'.ne']
    rw [he]
    field_simp
    ring
  · apply upper_of_regular _ (one_div_pos.mpr ht') ((div_lt_one ht').mpr ht)
    exact stretch_regularUpper_of_lists (D t) m h0 h1 (hu t) (lists_of_heavy _ _ (heavy _ _)) (hs t)

/-- For `p/q`, invert the transfer by writing `q = (m+1)*p + r`, `0 < r ≤ p`.
The predecessor `(p-r)/p` has smaller denominator. -/
theorem realized_fraction (q p : ℕ) (hpq : p < q) : RealizedDegree ((p : ℝ) / q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hz : p = 0
    · simpa [hz] using realized_zero
    have hp : 0 < p := by omega
    let k := (q-1)/p
    let r := (q-1)%p+1
    have hk : 1 ≤ k := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      omega
    have hr : 0 < r := Nat.succ_pos _
    have hrp : r ≤ p := Nat.mod_lt (q-1) hp
    have hdecomp : q = k*p+r := by
      have h := Nat.mod_add_div (q-1) p
      rw [Nat.mul_comm p _] at h
      dsimp [k,r]
      omega
    have hstep := realized_step (ih p hpq (p-r) (by omega)) (k-1)
    convert hstep using 1
    have hp' : (0:ℝ)<p := by exact_mod_cast hp
    have hq : (q:ℝ) = (k:ℝ)*p+r := by exact_mod_cast hdecomp
    rw [Nat.cast_sub hk, Nat.cast_one, Nat.cast_sub hrp, hq]
    have ht : (k : ℝ)-1+2-((p:ℝ)-r)/p = ((k:ℝ)*p+r)/p := by
      field_simp
      ring
    rw [ht, one_div, inv_div]

end T571
