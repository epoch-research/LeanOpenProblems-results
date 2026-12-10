import Submission.E713.TableBlocks
import Submission.E713.TableSharp

/-! # Local extraction outside the radius-two defect set -/
namespace E713.Table
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private lemma third {s : Finset V} (hs : s.card = 3) {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c, a ≠ c ∧ b ≠ c ∧ s = {a,b,c} := by
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card (s := ({a,b} : Finset V)) (t := s) (by simp [hs,hab])
  simp only [mem_insert,mem_singleton,not_or] at hn
  refine ⟨c,Ne.symm hn.1,Ne.symm hn.2,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff,ha,hb,hc]
  · simp [hs,hab,Ne.symm hn.1,Ne.symm hn.2]

private lemma outside {p q : V × V} {S : Finset (V × V)} (h : p ∉ grow G S) (hop : Opp G p q) : q ∉ S :=
  fun hq ↦ h (grows G hq (opp_sym G hop))
private lemma eq_three {p : V × V} (h : p ∉ defects G) : num G p = 3 := by simpa [defects] using h

/-- Nonambiguity is used at the original pair, never assumed at new
entries obtained by reversal. Those entries survive by full pairing. -/
theorem block_of_outside {a b : V} (hp : (a,b) ∉ grow G (grow G (defects G)))
    (hna : ¬ (capped G 3 3).amb a b) : ∃ c, Block G a b c := by
  let U := mates G a b
  have h0 := eq_three G (fun h ↦ hp (grow_self G _ (grow_self G _ h)))
  have hab : a ≠ b := by rintro rfl; simp [num,cn] at h0
  have uc : U.card = 3 := (pool_card G (p := (a,b)) hab).trans h0
  have opp {w z : V} (hw : w ∈ U) (hz : z ∈ U) (hn : w ≠ z) : Opp G (a,b) (w,z) := ⟨hab,hn,hw,hz⟩
  have h2 {w z i j : V} (hw : w ∈ U) (hz : z ∈ U) (hn : w ≠ z) (hi : i ∈ mates G w z) (hj : j ∈ mates G w z) (hne : i ≠ j) : cn G i j = 3 :=
    eq_three G (outside G (outside G hp (opp hw hz hn)) (q := (i,j)) ⟨hn,hne,hi,hj⟩)
  have produce {w z : V} (hw : w ∈ U) (hz : z ∈ U) (hn : w ≠ z) :
      ∃ c ∈ (capped G 3 3).out a b, mates G w z = {a,b,c} := by
    have hW := outside G hp (opp hw hz hn)
    have hc := (pool_card G (p := (w,z)) hn).trans (eq_three G (fun h ↦ hW (grow_self G _ h)))
    have ob := opp_sym G (opp hw hz hn)
    obtain ⟨c,hac,hbc,he⟩ := third hc ob.2.2.1 ob.2.2.2 hab
    refine ⟨c,(mem_capped G).mpr ⟨hab,hac,hbc,?_,(w,z),hn,?_⟩,he⟩
    · rw [← he]; exact fun i hi j hj hne ↦ (h2 hw hz hn hi hj hne).le
    · rw [bag_full G hc]; exact he.ge
  obtain ⟨w,hw,z,hz,hn⟩ := one_lt_card.mp (by rw [uc]; decide : 1 < U.card)
  obtain ⟨c,hm,he⟩ := produce hw hz hn
  obtain ⟨_,hac,hbc,_,_⟩ := (mem_capped G).mp hm
  have backward (u) (hu : u ∈ U) (v) (hv : v ∈ U) (hn' : u ≠ v) : mates G u v = {a,b,c} := by
    obtain ⟨d,hm',he'⟩ := produce hu hv hn'
    have cd := (card_le_one_iff (s := (capped G 3 3).out a b)).mp (by change ¬2 ≤ _ at hna; omega) hm' hm
    rwa [cd] at he'
  refine ⟨c,hab,hac,hbc,U,⟨by simp [hab,hac,hbc],uc,?_,backward⟩⟩
  intro i hi j hj hne
  have dg := h2 hw hz hn (he ▸ hi) (he ▸ hj) hne
  apply Eq.symm; apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨v,hv,hvu⟩ := exists_mem_ne (by omega : 1 < U.card) u
    have e := backward u hu v hv hvu.symm
    exact (opp_sym G (show Opp G (u,v) (i,j) from ⟨hvu.symm,hne,(show i ∈ mates G u v by rwa [e]),(show j ∈ mates G u v by rwa [e])⟩)).2.2.1
  · change (pool G (i,j)).card ≤ U.card; rw [pool_card G hne,uc]; exact dg.le

/-- Absolute ordered-hole budget. Diagonals are already in `defects`. -/
theorem holes_bound : (steiner G).holes ≤ (grow G (grow G (defects G))).card + (capped G 3 3).count := by
  let F := univ.filter fun p : V × V ↦ ¬(steiner G).Defined p
  have eq : (steiner G).holes = F.card := by
    unfold Round.Steiner.holes Round.loss Round.hits F; rw [card_filter]
    apply sum_congr rfl; intro p _; by_cases hx : (steiner G).Defined p <;> simp [hx]
  rw [eq]; apply le_trans _ (card_union_le (grow G (grow G (defects G))) (univ.filter fun p : V × V ↦ (capped G 3 3).amb p.1 p.2))
  apply card_le_card; intro p hp; by_contra nh
  obtain ⟨h1,h2⟩ := not_or.mp (fun hh ↦ nh (mem_union.mpr hh))
  obtain ⟨c,hc⟩ := block_of_outside G h1 (by simpa using h2)
  exact (mem_filter.mp hp).2 ⟨c,(steiner_iff ..).mpr hc⟩

end
end E713.Table
