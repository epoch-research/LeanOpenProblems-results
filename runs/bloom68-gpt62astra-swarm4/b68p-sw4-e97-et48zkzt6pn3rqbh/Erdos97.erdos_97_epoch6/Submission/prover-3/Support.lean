import Submission.Index
import Submission.SupportPacket0
import Submission.SupportPacket1
import Submission.SupportPacket2
import Submission.SupportPacket3

/-! # Strict supporting directions for 4096 dyadic boxes

Each packet has a common vertical coefficient. Inside a packet, the horizontal
coefficients increase along with the horizontal coordinates, so the two checks
on adjacent labels propagate to every pair. Outside it we compare against the
maximizing corner of each other packet's enclosing rectangle. The same integer
margin pays for the uncertainties of both sites being compared. -/

namespace E97
namespace Packet

private theorem rows (c : Fin 4) (i : Fin 1024) : chk c i := by
  have allSlots (j k : Fin 32) : chk c (slot j k) := by
    fin_cases c
    · exact packet0 j k
    · exact packet1 j k
    · exact packet2 j k
    · exact packet3 j k
  let j : Fin 32 := Fin.ofNat 32 (i.val / 32)
  let k : Fin 32 := Fin.ofNat 32 i.val
  have h : slot j k = i := by
    apply Fin.ext
    change 32*(i.val/32 % 32) + i.val%32 = i.val
    omega
  exact h ▸ allSlots j k

private theorem consecutive (c : Fin 4) (j : Fin 1023) : adj c j.castSucc j.succ := by
  have h := (rows c j.castSucc).2.2.2 (show j.val+1 < 1024 by omega)
  have he : j.castSucc + 1 = j.succ := by
    apply Fin.ext
    change (j.val+1)%1024 = j.val+1
    omega
  exact he ▸ h

private theorem m_nonneg : 0 ≤ margin := by decide
private abbrev Rank := Fin 4 × Fin 1024
private def siteLabel (s : Rank) : Fin 4096 := label s.1 s.2

private theorem separated (s t : Rank) (hne : t ≠ s) :
    score (horiz s.1 s.2) (vert s.1) (XYx (siteLabel t)) (XYy (siteLabel t)) + margin <
    score (horiz s.1 s.2) (vert s.1) (XYx (siteLabel s)) (XYy (siteLabel s)) := by
  obtain ⟨c,k⟩ := s
  obtain ⟨d,l⟩ := t
  by_cases h : d = c
  · subst d
    have h' : l ≠ k := fun e => hne (e ▸ rfl)
    exact chain (xx c) (yy c) (horiz c) (vert c) margin m_nonneg (consecutive c) h'
  · have hu := (box d).upper_bound (rows d l).1 (horiz c k) (vert c)
    exact Int.lt_of_le_of_lt (Int.add_le_add_right hu margin) ((rows c k).2.2.1 d h)

/-- No unverified permutation assertion is needed. Strict separation makes the
label map injective and the two finite types have the same cardinality. -/
private theorem covered : Function.Surjective siteLabel := by
  refine ((Fintype.bijective_iff_injective_and_card siteLabel).mpr ⟨?_, by simp [Rank]⟩).2
  intro s t he
  by_contra hn
  have hs := separated t s hn
  rw [he] at hs
  linarith only [hs, m_nonneg]

/-- A strict integer supporting inequality, including a two-box error allowance. -/
theorem center_support (i : Fin 4096) : ∃ a b : ℤ, ∀ j : Fin 4096, j ≠ i →
    a*XYx j+b*XYy j + 2*(|a|+|b|) < a*XYx i+b*XYy i := by
  obtain ⟨s, rfl⟩ := covered i
  refine ⟨horiz s.1 s.2, vert s.1, ?_⟩
  intro j hj
  obtain ⟨t, rfl⟩ := covered j
  exact Int.lt_of_le_of_lt (Int.add_le_add_left (rows s.1 s.2).2.1 _)
    (separated s t (fun h => hj (h ▸ rfl)))

private theorem linear_error (a b : ℝ) {X Y x y : ℝ} (hx : |X - x| ≤ 1) (hy : |Y - y| ≤ 1) :
    |(a*X+b*Y) - (a*x+b*y)| ≤ |a|+|b| := calc
  _ = |a*(X-x) + b*(Y-y)| := by congr 1; ring
  _ ≤ |a*(X-x)| + |b*(Y-y)| := abs_add_le _ _
  _ = |a| * |X-x| + |b| * |Y-y| := by rw [abs_mul, abs_mul]
  _ ≤ |a| * 1 + |b| * 1 := add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  _ = _ := by simp

end Packet

/-- Every placement in the given boxes has each of its sites strictly exposed. -/
theorem exposed_of_boxes (U : Fin 4 → Fin 8 → ℂ)
    (hx : ∀ s : State, |(site U s).re * (2:ℝ)^400 - (XYx (idx s) : ℝ)| ≤ 1)
    (hy : ∀ s : State, |(site U s).im * (2:ℝ)^400 - (XYy (idx s) : ℝ)| ≤ 1) :
    ∀ s : State, ∃ A B : ℝ, ∀ t : State, t ≠ s →
      A * (site U t).re + B * (site U t).im < A * (site U s).re + B * (site U s).im := by
  intro s
  obtain ⟨a, b, h⟩ := Packet.center_support (idx s)
  refine ⟨a, b, ?_⟩
  intro t hne
  have hg := h (idx t) (fun he => hne (idx_injective he))
  have gap : (a:ℝ)*(XYx (idx t):ℝ)+(b:ℝ)*(XYy (idx t):ℝ) + 2*(|(a:ℝ)|+|(b:ℝ)|) <
      (a:ℝ)*(XYx (idx s):ℝ)+(b:ℝ)*(XYy (idx s):ℝ) := by exact_mod_cast hg
  have lo := (abs_le.mp (Packet.linear_error a b (hx s) (hy s))).1
  have hi := (abs_le.mp (Packet.linear_error a b (hx t) (hy t))).2
  have compare {S T xs xt e : ℝ} (ls : -e ≤ S-xs) (ht : T-xt ≤ e)
      (h : xt + 2*e < xs) : T < S := by linarith
  apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2^400)).mp
  simpa only [add_mul, mul_assoc] using compare lo hi gap

end E97
