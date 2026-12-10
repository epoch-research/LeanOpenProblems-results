import FormalConjecturesUtil

/-! # Coloring the graph of words at small Hamming distance -/

namespace Erdos66.ABBA

open Finset

/-- A finite graph is `k`-colorable if every degree is strictly less than `k`. -/
private theorem greedy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hdeg : ∀ v, G.degree v < k) : G.Colorable k := by
  classical
  have extend (s : Finset V) : ∃ f : V → Fin k,
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → f x ≠ f y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    | insert a s _ ih =>
      obtain ⟨f, hf⟩ := ih
      have hlt : ((G.neighborFinset a).image f).card < (univ : Finset (Fin k)).card := by
        simpa using card_image_le.trans_lt (hdeg a)
      obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
      have fresh {v} (hv : G.Adj a v) : f v ≠ c :=
        fun he => hc (mem_image.mpr ⟨v, (G.mem_neighborFinset a v).2 hv, he⟩)
      refine ⟨fun v => if v = a then c else f v, ?_⟩
      intro x hx y hy hxy
      simp only [mem_insert] at hx hy
      dsimp only
      split_ifs with ex ey ey
      · exact (hxy.ne (ex.trans ey.symm)).elim
      · subst x; exact (fresh hxy).symm
      · subst y; exact fresh hxy.symm
      · exact hf x (hx.resolve_left ex) y (hy.resolve_left ey) hxy
  obtain ⟨f, hf⟩ := extend univ
  exact ⟨SimpleGraph.Coloring.mk f fun {x y} => hf x (mem_univ x) y (mem_univ y)⟩

/-- Count by the set `D` of differing coordinates: each fiber injects into `D → Fin B`. -/
private theorem hammingBall_card_le {B L r : ℕ} (hB : 0 < B) (x : Fin L → Fin B) :
    (univ.filter fun y => hammingDist x y ≤ r).card ≤ 2 ^ L * B ^ r := by
  classical
  let ball := univ.filter fun y => hammingDist x y ≤ r
  let diff (y : Fin L → Fin B) := univ.filter fun i => x i ≠ y i
  change ball.card ≤ _
  calc
    ball.card ≤ B ^ r * (ball.image diff).card := by
      apply card_le_mul_card_image
      intro D hD
      obtain ⟨w, hw, he⟩ := mem_image.mp hD
      have hDr : D.card ≤ r := by rw [← he]; exact (mem_filter.mp hw).2
      calc
        (ball.filter fun y => diff y = D).card ≤ (univ : Finset (D → Fin B)).card := by
          apply card_le_card_of_injOn (fun (y : Fin L → Fin B) (i : D) => y i)
            (fun _ _ => mem_univ _)
          intro y hy z hz h
          funext i
          by_cases hi : i ∈ D
          · exact congrFun h ⟨i, hi⟩
          · have off {v} (hv : v ∈ ball.filter fun t => diff t = D) : x i = v i := by
              have hn : i ∉ diff v := fun him => hi ((mem_filter.mp hv).2 ▸ him)
              simpa [diff] using hn
            exact (off hy).symm.trans (off hz)
        _ = B ^ D.card := by simp
        _ ≤ B ^ r := Nat.pow_le_pow_right hB hDr
    _ ≤ B ^ r * Fintype.card (Finset (Fin L)) := Nat.mul_le_mul_left _ (card_le_univ _)
    _ = _ := by simp [Nat.mul_comm]

/-- No color class contains two distinct words at Hamming distance at most `r`. -/
theorem exists_ecc_coloring (B L r : ℕ) (hB : 2 ≤ B) :
    ∃ ec : (Fin L → Fin B) → Fin (2 ^ L * B ^ r),
      ∀ x y, ec x = ec y → hammingDist x y ≤ r → x = y := by
  classical
  let G : SimpleGraph (Fin L → Fin B) := {
    Adj x y := x ≠ y ∧ hammingDist x y ≤ r
    symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [hammingDist_comm y x] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hB' : 0 < B := by omega
  have hdeg (x) : G.degree x < 2 ^ L * B ^ r := by
    apply lt_of_lt_of_le _ (hammingBall_card_le hB' x (r := r))
    apply card_lt_card
    apply (ssubset_iff_of_subset ?_).2 ⟨x, by simp, G.notMem_neighborFinset_self x⟩
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, ((G.mem_neighborFinset x y).1 hy).2⟩
  obtain ⟨ec⟩ := greedy G (by positivity) hdeg
  exact ⟨ec, fun x y he hd => by_contra fun hn => ec.valid (show G.Adj x y from ⟨hn, hd⟩) he⟩

end Erdos66.ABBA
