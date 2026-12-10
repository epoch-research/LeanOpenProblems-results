import Submission.E713.PortMatch

/-! # The bounded-codegree part of the blocked-square estimate

For a low blocked secondary `(a,b)` and its common neighbor `z`, almost every neighbor `c`
of `a` gives a simple poor three-path `b-z-a-c`. On charging to `(b,c)`, a single
transversal works simultaneously for *all* paths to these endpoints. The two codegree
cutoffs bound collisions at its labels in the two respective path positions. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

/-- The two interior labels of simple paths `b-z-a-c`, with cutoffs on both ways of
completing a path once an interior label is fixed. -/
def lowPathSteps (G : SimpleGraph V) (L t : ℕ) (b c : V) : Finset (V×V) :=
  univ.filter (fun p => p.1 ≠ b ∧ p.1 ≠ c ∧ p.2 ≠ b ∧ p.2 ≠ c ∧
    G.Adj b p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 c ∧ C G p.2 b ≤ L ∧ C G p.1 c ≤ t)

/-- Two-sided truncated load at poor endpoints (not necessarily a dart). -/
theorem card_lowPathSteps_le {G : SimpleGraph V} {k : ℕ} {b c : V}
    (hpoor : ¬PathPack G k b c) (L t : ℕ) : (lowPathSteps G L t b c).card ≤ 2*k*(t+L) := by
  classical
  obtain ⟨W,hW,hit⟩ := pathPack_transversal hpoor
  let X (w : V) : Finset (V×V) := if C G w c ≤ t then (matchCommon G w c).image (Prod.mk w) else ∅
  let Y (w : V) : Finset (V×V) := if C G w b ≤ L then (matchCommon G w b).image (fun z => (z,w)) else ∅
  have hX (w : V) : (X w).card ≤ t := by
    by_cases hw : C G w c ≤ t
    · simpa only [X,if_pos hw] using (card_image_le (s := matchCommon G w c)
        (f := Prod.mk w)).trans hw
    · simp [X, hw]
  have hY (w : V) : (Y w).card ≤ L := by
    by_cases hw : C G w b ≤ L
    · simpa only [Y,if_pos hw] using (card_image_le (s := matchCommon G w b)
        (f := fun z => (z,w))).trans hw
    · simp [Y, hw]
  have hsub : lowPathSteps G L t b c ⊆ W.biUnion (fun w => X w ∪ Y w) := by
    rintro ⟨z,a⟩ hp
    obtain ⟨hzb,hzc,hab,hac,hbz,hza,hac',hL,ht⟩ := (mem_filter.mp hp).2
    rcases hit z a hzb hzc hab hac hbz hza hac' with hz | ha
    · apply mem_biUnion.mpr
      refine ⟨z,hz,mem_union_left _ ?_⟩
      simp only [X, if_pos ht]
      exact mem_image_of_mem (Prod.mk z) (mem_matchCommon.mpr ⟨hza,hac'.symm⟩)
    · apply mem_biUnion.mpr
      refine ⟨a,ha,mem_union_right _ ?_⟩
      simp only [Y, if_pos hL]
      exact mem_image_of_mem (fun z => (z,a)) (mem_matchCommon.mpr ⟨hza.symm,hbz⟩)
  exact (card_le_card hsub).trans <| (card_biUnion_le_card_mul W _ (t+L)
    (fun w _ => (card_union_le _ _).trans (Nat.add_le_add (hX w) (hY w)))).trans
    (Nat.mul_le_mul_right _ hW)

/-- Choices of `c` after fixing a blocked secondary and a common neighbor `z`. -/
private def lowChoices (G : SimpleGraph V) (t : ℕ) (a b z : V) : Finset V :=
  G.neighborFinset a \ insert z (insert b (nearF G z t ∪ Eligible G bigK a b))

private theorem lowChoices_spec {G : SimpleGraph V} {t : ℕ} {a b z c : V}
    (hc : c ∈ lowChoices G t a b z) :
    G.Adj a c ∧ c ≠ z ∧ c ≠ b ∧ ¬PathPack G bigK b c ∧ C G z c < t := by
  obtain ⟨h0,hn⟩ := mem_sdiff.mp hc
  have ha := (mem_neighborFinset _ _ _).mp h0
  obtain ⟨hcz,hcb,hnear,hel⟩ : c ≠ z ∧ c ≠ b ∧ c ∉ nearF G z t ∧ c ∉ Eligible G bigK a b := by
    simpa only [mem_insert, mem_union, not_or] using hn
  refine ⟨ha,hcz,hcb,fun h => hel (mem_filter.mpr ⟨mem_univ _,hcb,ha,h⟩), ?_⟩
  exact lt_of_not_ge fun h => hnear (mem_filter.mpr ⟨mem_univ _,hcz.symm,h⟩)

private theorem lowChoices_many {G : SimpleGraph V} {t B d : ℕ} {a b z : V}
    (hd : d ≤ G.degree a) (hnear : (nearF G z t).card ≤ B) (hbl : ¬Strong G a b) :
    d-(B+bigK+2) ≤ (lowChoices G t a b z).card := by
  classical
  let U := nearF G z t ∪ Eligible G bigK a b
  have hu : U.card ≤ B+bigK := (card_union_le _ _).trans
    (Nat.add_le_add hnear (le_of_lt (lt_of_not_ge hbl)))
  have hba := card_insert_le b U
  have hza := card_insert_le z (insert b U)
  have he : G.degree a ≤ (lowChoices G t a b z).card + (insert z (insert b U)).card :=
    card_le_card_sdiff_add_card
  omega

/-- Finite estimate for the entire low-codegree strongly blocked wedge mass. Choose
`t` small compared with the lower nonisolated degree `d`, after fixing `L`. Only an
upper bound on the size of the near-neighbor sets at threshold `t` is needed. -/
theorem sum_lowBlocked_le (G : SimpleGraph V) (L t B d : ℕ)
    (hd : ∀ v, G.degree v = 0 ∨ d ≤ G.degree v) (hnear : ∀ z, (nearF G z t).card ≤ B) :
    (d-(B+bigK+2)) * (∑ p ∈ lowBlocked G L, C G p.1 p.2) ≤
      2*bigK*(t+L)*(Fintype.card V)^2 := by
  classical
  let S : Finset (Σ _ : V×V, V) := (lowBlocked G L).sigma (fun p => matchCommon G p.1 p.2)
  let F (w : Σ _ : V×V, V) := (lowChoices G t w.1.1 w.1.2 w.2).image (Prod.mk w.1.2)
  let e (b : V) (q : V×V) : Σ _ : V×V, V := ⟨(q.2,b),q.1⟩
  let H (q : V×V) := if PathPack G bigK q.1 q.2 then ∅ else (lowPathSteps G L t q.1 q.2).image (e q.1)
  have hS : S.card = ∑ p ∈ lowBlocked G L, C G p.1 p.2 := by simp [S, card_sigma]
  have hlo (w : Σ _ : V×V, V) (hw : w ∈ S) : d-(B+bigK+2) ≤ (F w).card := by
    obtain ⟨hp,hz⟩ := mem_sigma.mp hw
    obtain ⟨hPb,_⟩ := mem_filter.mp hp
    obtain ⟨_,hbl⟩ := (mem_filter.mp hPb).2
    have haz := (mem_matchCommon.mp hz).1
    have hd' := (hd w.1.1).resolve_left ((G.degree_pos_iff_exists_adj _).mpr ⟨_, haz⟩).ne'
    simpa only [F, card_image_of_injective _ (Prod.mk_right_injective _)] using
      lowChoices_many hd' (hnear w.2) hbl
  have inc : ∀ w ∈ S, ∀ q ∈ F w, q ∈ (univ : Finset (V×V)) ∧ w ∈ H q := by
    rintro ⟨⟨a,b⟩,z⟩ hw _ hq
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hq
    obtain ⟨hp,hz⟩ := mem_sigma.mp hw
    obtain ⟨hPb,hL⟩ := mem_filter.mp hp
    obtain ⟨hab,_⟩ := (mem_filter.mp hPb).2
    obtain ⟨haz,hbz⟩ := mem_matchCommon.mp hz
    obtain ⟨hac,hcz,_,hpoor,ht⟩ := lowChoices_spec hc
    refine ⟨mem_univ _,?_⟩
    change _ ∈ if PathPack G bigK b c then ∅ else (lowPathSteps G L t b c).image (e b)
    rw [if_neg hpoor]
    exact mem_image.mpr ⟨(z,a),mem_filter.mpr ⟨mem_univ _,hbz.ne.symm,hcz.symm,hab,hac.ne,
      hbz,haz.symm,hac,hL,ht.le⟩,rfl⟩
  have hhi (q : V×V) : (H q).card ≤ 2*bigK*(t+L) := by
    by_cases h : PathPack G bigK q.1 q.2
    · simp [H,h]
    · simpa only [H, if_neg h] using (card_image_le (s := lowPathSteps G L t q.1 q.2)
        (f := e q.1)).trans (card_lowPathSteps_le h L t)
  calc
    _ = ∑ _ ∈ S, (d-(B+bigK+2)) := by simp [← hS, Nat.mul_comm]
    _ ≤ ∑ w ∈ S, (F w).card := sum_le_sum hlo
    _ ≤ ∑ q : V×V, (H q).card := match_card_swap_le S univ F H inc
    _ ≤ ∑ _ : V×V, 2*bigK*(t+L) := sum_le_sum fun q _ => hhi q
    _ = _ := by simp [sq, Nat.mul_comm]

end E713.Port
