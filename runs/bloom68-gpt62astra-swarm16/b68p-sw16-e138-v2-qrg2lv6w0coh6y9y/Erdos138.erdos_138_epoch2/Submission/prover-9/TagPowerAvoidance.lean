import Submission.TagFineAssembly
import Submission.TagJointTable
import Submission.TagReady
import Submission.IntervalFamilies
import Submission.TagEdges
import Submission.TagCoarse

/-! An independent end-to-end consumer of the two sparse refinements at the actual
power schedule. The conclusion has the zero-based positive-step convention of PowerBridge. -/

namespace Erdos138.TagPower
open Filter Finset TagFine Tag.Scale IntervalFamilies

/-- For every exponential base, all sufficiently large lengths on the fifteenth-power
subsequence have an avoiding ordinary interval colouring. -/
theorem powerInput (D : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ c : ℕ → Bool,
    ∀ a d : ℕ, 0 < d → a+(kLen t-1)*d < size D t →
      ¬ ∀ j < kLen t, c (a+j*d) = c a := by
  classical
  obtain ⟨R,R0,hR,hR0,ready⟩ := choose_budgets D 16 512 (by norm_num)
    (fun r => 256*(r:ℝ)) (fun r hr => by positivity)
  filter_upwards [ready, eventually_channels.{0}, eventually_exception_mass.{0} D
    (c := 1/512) (by norm_num), eventually_ge_atTop (2:ℕ)] with t ht hp' hex' ht2
  let k := kLen t
  let m := nDim t
  let B := radix D t
  let M := grid t
  let T := Palette m M
  let ee := edges (size D t) k
  have htpos : 0 < t := by omega
  have hk : 2 ≤ k := ht2.trans (Nat.le_self_pow (by decide : 15 ≠ 0) _)
  have hM : 0 < M := pow_pos (by omega : 0 < k) _
  have hm : 0 < m := pow_pos htpos _
  have hB : 0 < B := pow_pos (by decide : 0 < 2) _
  have hgrid : 2*k < M := calc
    2*k ≤ k*k := Nat.mul_le_mul_right k hk
    _ = k^2 := (pow_two _).symm
    _ < k^4 := Nat.pow_lt_pow_right (by omega) (by decide)
  have hT : Fintype.card T ≤ tagBound t := (card_palette m M).le
  have hE : ee.card ≤ (size D t)^2 := card_edges_le ..
  obtain ⟨p,hp,hpl⟩ := hp' T hT
  let cat := catalogue m k M hM
  let _ : Nonempty T := ⟨fun _ => ⟨0, hM⟩⟩
  obtain ⟨b,hb⟩ := exists_coarse_guard (T := T) jointTable k (shortLen t) (cutoff t) cat
    (cutoff_mass t) (ht.coarse cat.card (by
      simpa only [Nat.pow_mul] using card_catalogue_le m k M hM))
  let w' := w m B M hM
  let q' := q m B
  have F (e : ℕ × ℕ) (he : e ∈ ee) : QuadPath k (w' e) (q' e) (cap D t) := by
    obtain ⟨hd,hfit⟩ := mem_edges_fit he
    exact quadPathAll hM e hm hB hgrid hd (fun i hi => by
      simpa only [B,m,radix_pow_dim] using hfit i hi)
  obtain ⟨C,hC⟩ := refine_paths jointTable ee k (shortLen t) (hugeLen t) (cap D t)
    R R0 (maxPrime t) hR hR0 (pow_pos htpos 8) (Nat.pow_le_pow_right htpos (by decide : 8 ≤ 15))
    (pow_pos htpos 11) (Nat.pow_le_pow_right htpos (by decide : 11 ≤ 15))
    (Nat.mul_pos hm (pow_pos hB 2)) p hp b w' q' F
    (fun e _ => hb (w' e) (mem_catalogue hM (by omega : 0 < k) e))
    (fun A ha hA => by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hex' A ha hA T p (fun x => (hp x).1) hpl)
    (ht.modular (Fintype.card T) ee.card hT hE) (ht.integer (Fintype.card T) ee.card hT hE)
  let c (n : ℕ) := C (tagAt m B M hM n, normAt m B n)
  refine ⟨c, ?_⟩
  intro a d hd hfit hmono
  have he : (a,d) ∈ ee := (mem_edges hk).2 ⟨hd,hfit⟩
  obtain ⟨i,hi,hz⟩ := hC (a,d) he (!(c a))
  change c (a+i*d) = !(c a) at hz
  rw [hmono i hi] at hz
  cases h : c a <;> simp [h] at hz

end Erdos138.TagPower
