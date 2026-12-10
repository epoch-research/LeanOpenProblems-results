import Submission.HeavyInterface
import Submission.RichColumns
import Submission.PinnedFamily
import Submission.PrefixSelect
import Submission.ApexGreedy
import Submission.TwoApexBound
import Submission.Base
import Submission.LowerInterface

/-! # Assembly of the upper and lower extremal bounds -/

namespace Erdos571
open Function Filter Finset SimpleGraph

namespace Routing

/-- An abundant path family whose endpoint multiplicity is large but whose pinned
multiplicities are bounded forces the two-apex graph. -/
theorem all_heavy_step {V E : Type} [Fintype V] [Fintype E] (L : Apex.Pattern V E) (k : ℕ) :
    HeavyStep L k := by
  classical
  intro K z j b hK hz hj hj' hb
  let s := Fintype.card V
  let Q := apexCap L k + 1
  obtain ⟨C,M₀,d₀,hC,hrich⟩ := rich_columns K z j (s+1) (apexCap L k) (k+1) b hj hK hz hb
  let B₀ := (s+1)*b
  let T₀ := (s+Q)*K^(j-1)*C
  let M := M₀+B₀+T₀+1
  refine ⟨M,d₀+1,?_⟩
  intro n _ G _ d A hd hdeg hvalid hden hbig hpin
  letI : DecidableEq (Fin n) := Classical.decEq _
  obtain ⟨v,S,X,hS,hXcount,hSadj,hXne,hsupply⟩ := hrich G d M A (by omega) (by dsimp [M];omega)
    hdeg hvalid (by simpa using hden) (by convert! hbig using 0 <;> congr! 15) (by convert! hpin using 0 <;> congr! 15)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y0,hy0⟩ := hSne
  let Y := S.erase y0
  have hY : #Y = s := by simp [Y, card_erase_of_mem hy0, hS]
  let B := insert v Y
  have hy0B : y0 ∉ B := by
    simp only [B, Y, mem_insert, mem_erase,ne_self_iff_false,false_and, or_false]
    exact (hSadj _ hy0).ne.symm
  have hXB : ∀ x ∈ X, x ∉ B := by
    intro x hx hB
    rcases mem_insert.mp hB with rfl|hY'
    · exact hXne _ hx rfl
    · exact (hsupply _ hx _ (mem_erase.mp hY').2).1 rfl
  have hBcard : #B ≤ s+1 := (card_insert_le _ _).trans_eq (by rw [hY])
  obtain ⟨P,hPA,hpnum,hp⟩ := pinned_family G A X B y0 M b hvalid hXB hy0B
    (fun x hx ↦ (hsupply _ hx _ hy0).2.1) (fun x _ v _ ↦ by convert! hpin (x,y0) v using 0 <;> congr! 15)
  have hdpos : 0<d := by omega
  have hXpos : 0 < #X := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh, Nat.ne_of_gt hdpos] at hXcount
  have hPbig : (s+Q)*(K*d)^(j-1) < #P := by
    have hM : T₀ < M-#B*b := by
      have hh : #B*b ≤ B₀ := Nat.mul_le_mul_right b hBcard
      dsimp [M]; omega
    calc
      (s+Q)*(K*d)^(j-1) = (s+Q)*K^(j-1)*d^(j-1) := by rw [mul_pow];ring
      _ ≤ (s+Q)*K^(j-1)*(C*#X) := Nat.mul_le_mul_left _ hXcount
      _ = T₀*#X := by dsimp [T₀];ring
      _ < (M-#B*b)*#X := Nat.mul_lt_mul_of_pos_right hM hXpos
      _ ≤ _ := hpnum
  have splitB {x : Fin n} (h : x ∉ B) : x ≠ v ∧ x ∉ Y := by simpa [B] using h
  have cf {Z : Finset (Fin n)} (hn : ∀ x∈Z, x∉B) : v ∉ Z ∧ Disjoint Z Y := by
    exact ⟨fun h ↦ (splitB (hn _ h)).1 rfl, Finset.disjoint_left.mpr (fun _ hx hy ↦ (splitB (hn _ hx)).2 hy)⟩
  by_cases he : (k+1-j)%2=0
  · obtain ⟨w,hw,Z,hZX,hZ,hz'⟩ := select_even G (K*d) j s hj hdeg P X B y0 hp
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right s Q)) hPbig)
    obtain ⟨hwv,hwY⟩ := splitB hw
    obtain ⟨hvZ,hZY⟩ := cf (fun x hx ↦ (hz' x hx).1)
    apply apex_greedy_even L k w v Z Y hwv hwY hvZ hZY hZ.ge hY.ge (fun x hx ↦ (hz' x hx).2)
      (fun y hy ↦ hSadj _ (mem_erase.mp hy).2)
    intro x hx y hy W hW
    obtain hr := (hsupply _ (hZX hx) _ (mem_erase.mp hy).2).2.2 ((k+1-j)/2) (by omega) W hW
    rwa [show j+2*((k+1-j)/2) = k+1 by omega] at hr
  · obtain ⟨w,hw,Z,hZ,hz'⟩ := select_odd G (K*d) j s Q hj hdeg P X B y0 hp hPbig
    obtain ⟨hwv,hwY⟩ := splitB hw
    obtain ⟨hvZ,hZY⟩ := cf (fun x hx ↦ (hz' x hx).1)
    apply apex_greedy_odd L k w v Z Y X (by omega) hwv hwY hvZ hZY hZ.ge hY.ge (fun x hx ↦ (hz' x hx).2.1)
      (fun y hy ↦ hSadj _ (mem_erase.mp hy).2) (fun x hx ↦ (hz' x hx).2.2)
    intro x hx y hy W hW
    obtain hr := (hsupply _ hx _ (mem_erase.mp hy).2).2.2 ((k+1-j)/2) (by omega) W hW
    rwa [show j+2*((k+1-j)/2) = k by omega] at hr

end Routing

/-- Uniform two-apex upper transfer. -/
theorem upper_rule : Realization.ApexRule := fun L k x hc hx hx' h ↦
  Routing.two_apex_upper_of_heavy L k x hc hx hx' h (Routing.all_heavy_step L k)

end Erdos571
