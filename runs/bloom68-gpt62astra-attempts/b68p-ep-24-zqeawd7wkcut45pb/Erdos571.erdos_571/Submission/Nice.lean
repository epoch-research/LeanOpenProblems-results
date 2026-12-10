import Submission.Interfaces
import Submission.NiceStages

/-! # From the heavy-path alternative to nice paths

Clean all lengths through `k+1`, counting extensions lost by the full length-`k+3`
family. Average over ordered endpoints. The light middle path bounds the first/last
neighbor multiplicity, and the two light pieces at an internal vertex bound its
multiplicity. No additional coloring of the paths is used.
-/

namespace E571
noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace Nice

private theorem large_fiber {W : Type} [Fintype W] [Nonempty W] {n : ℕ}
    (S : Finset (Seq W n)) : ∃ u v : W,
    S.card ≤ Fintype.card W * Fintype.card W * (fiber₂ S u v).card := by
  classical
  obtain ⟨⟨u,v⟩,_,hm⟩ := exists_max_image (univ : Finset (W × W))
    (fun r => (fiber₂ S r.1 r.2).card) univ_nonempty
  refine ⟨u,v,?_⟩
  calc
    _ = ∑ r : W × W, (fiber₂ S r.1 r.2).card := by
      rw [card_eq_sum_card_fiberwise (s := S) (f := fun p => (p 0, p (Fin.last n)))
        (fun _ _ => mem_univ _)]
      apply sum_congr rfl; rintro ⟨x,y⟩ _; simp [fiber₂]
    _ ≤ ∑ _r : W × W, (fiber₂ S u v).card := sum_le_sum hm
    _ = _ := by simp

private theorem card_middle {W : Type} {G : SimpleGraph W} {Q : (n : ℕ) → Finset (Seq W n)}
    (hQ : Hereditary G Q) {k : ℕ} (u v x y : W) :
    ((fiber₂ (Q (k+3)) u v).filter fun p => p 1 = x ∧ p (penIdx k) = y).card ≤
      (fiber₂ (Q (k+1)) x y).card := by
  classical
  let mid (p : Seq W (k+3)) := cut p 1 (k+1) (by omega)
  have hm (p : Seq W (k+3)) : mid p (Fin.last (k+1)) = p (penIdx k) := by
    apply congrArg p; apply Fin.ext; change 1+(k+1) = k+2; omega
  apply card_le_card_of_injOn mid
  · intro p hp
    obtain ⟨hpf,hx,hy⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hQ.slice (mem_filter.mp hpf).1 1 (k+1) (by omega),hx,(hm p).trans hy⟩
  · intro p hp q hq he
    obtain ⟨_,hp₀,hp₁⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨_,hq₀,hq₁⟩ := mem_filter.mp (mem_filter.mp hq).1
    funext t
    by_cases h₀ : t.val = 0
    · obtain rfl : t = 0 := Fin.ext h₀
      exact hp₀.trans hq₀.symm
    by_cases h₁ : t.val = k+3
    · obtain rfl : t = Fin.last (k+3) := Fin.ext h₁
      exact hp₁.trans hq₁.symm
    exact eq_on_cut (a := 1) (j := k+1) (h := by omega) he t (by omega) (by omega)

/-- Choosing `B = b*a+1` leaves at least one unit of volume after paying for deletion. -/
private theorem remaining {b a vol total good : ℕ} (ht : vol ≤ b * total)
    (hs : (b*a+1) * total ≤ (b*a+1) * good + a * vol) :
    vol ≤ (b*(b*a+1)) * good := by
  have h : (b*a) * vol + vol ≤ (b*a) * vol + (b*(b*a+1)) * good := calc
    _ = (b*a+1)*vol := by ring
    _ ≤ (b*a+1)*(b*total) := Nat.mul_le_mul_left _ ht
    _ = b*((b*a+1)*total) := by ring
    _ ≤ b*((b*a+1)*good + a*vol) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring
  omega

end Nice

open Nice

/-- `k` is the number of internal vertices in a replacement path. -/
theorem nicePaths {V E : Type} (P : Pat V E) (k : ℕ) : HeavyStep P k → NicePaths P k := by
  classical
  intro heavy K
  let L := k+3
  let b := 2^L
  let a := k * charge K L
  let B := b*a+1
  obtain ⟨F,d₁,hstage⟩ := stages heavy K B k le_rfl
  let C := max (b*B) (max F (F*F)) + 1
  have hbig : b*B ≤ C := (Nat.le_max_left ..).trans (Nat.le_succ _)
  have hcap : max F (F*F) ≤ C := (Nat.le_max_right ..).trans (Nat.le_succ _)
  refine ⟨C, max d₁ (2*L), Nat.succ_pos _, ?_⟩
  intro W _ _ G c d hd hc hdeg hfree
  obtain ⟨Q,hQ,hshort,hsize⟩ := hstage W G c d ((le_max_left ..).trans hd) hc hdeg hfree
  have hgreedy := greedy_paths (fun x => (hdeg x).1) ((le_max_right ..).trans hd)
  have hgood : Fintype.card W * d^L ≤ (b*B) * (Q L).card :=
    remaining (b := b) (a := a) hgreedy hsize
  obtain ⟨u,v,hfiber⟩ := large_fiber (Q L)
  refine ⟨u,v, fiber₂ (Q L) u v, ?_, ?_, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_left (c := Fintype.card W) ?_ Fintype.card_pos
    calc
      _ ≤ b*B * (Q L).card := hgood
      _ ≤ C * (Fintype.card W * Fintype.card W * (fiber₂ (Q L) u v).card) :=
        Nat.mul_le_mul hbig hfiber
      _ = _ := by ring
  · intro p hp
    obtain ⟨hpQ,hu,hv⟩ := mem_filter.mp hp
    exact ⟨hQ.path hpQ,hu,hv⟩
  · intro x y
    exact (card_middle hQ (k := k) u v x y).trans ((hshort (k+1) (by omega) le_rfl x y).trans
      ((le_max_left ..).trans hcap))
  · intro i z
    have hi : (innerIdx i).val = i.val+2 := rfl
    have h₁ := hshort (innerIdx i).val (by omega) (by omega) u z
    have h₂ := hshort (k+3-(innerIdx i).val) (by omega) (by omega) z v
    exact (card_split hQ u v z (innerIdx i)).trans
      ((Nat.mul_le_mul h₁ h₂).trans ((le_max_right ..).trans hcap))

end
end E571
