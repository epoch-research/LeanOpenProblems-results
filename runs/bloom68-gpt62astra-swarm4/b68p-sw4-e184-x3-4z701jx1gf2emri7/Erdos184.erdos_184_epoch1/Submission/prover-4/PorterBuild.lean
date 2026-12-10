import Submission.PortSketchAPI
import Submission.PlainRouter
import Submission.SolveBlueprint
import Submission.PorterArithmetic

/-! # From sparse port sketches to a porter solver

A nonempty core family pays for both the retained vertices and the sketch's frame fee.
The actual routing uses only the internal bank, at the parameters in `Porter.budgets`.
-/

namespace E184
namespace Porter

/-- A singleton cut at a core vertex supplies `h` distinct neighbors other than itself. -/
private theorem core_count_mass {v : Nodes} {bank : Edges} {cs : List Nodes} {q : ℕ}
    (hp : 0 < q) (hg : IsGraph v bank) (F : CoreFamily v bank (v.card/q) cs) (hne : cs ≠ []) :
    cs.length ≤ q ∧ v.card/q ≤ (carriers cs).card := by
  let h := v.card/q
  have size (c : Nodes) (hc : c ∈ cs) : h+1 ≤ c.card := by
    have two := F.two c hc
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.card by omega)
    have sub : nbrs c bank x ⊆ c.erase x := by
      intro y hy
      obtain ⟨hyc, hxy⟩ := mem_nbrs.mp hy
      exact Finset.mem_erase.mpr ⟨(hg hxy).2.2.symm, hyc⟩
    have bound : h ≤ (c.erase x).card :=
      (expand_minDegree (F.expansion c hc) two hx).trans (Finset.card_le_card sub)
    rw [Finset.card_erase_of_mem hx] at bound
    omega
  have total : cs.length*(h+1) ≤ v.card := calc
    cs.length*(h+1) = (cs.map (fun _ => h+1)).sum := by simp
    _ ≤ (cs.map Finset.card).sum := List.sum_le_sum size
    _ = (carriers cs).card := Local.sum_card_carriers F.pairwise_disjoint
    _ ≤ v.card := Finset.card_le_card (Enrich.carriers_subset F)
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hne
  exact ⟨Nat.le_of_mul_le_mul_right (total.trans (Nat.lt_mul_div_succ v.card hp).le) (Nat.zero_lt_succ h),
    (Nat.le_succ h).trans ((size c hc).trans (Finset.card_le_card (Local.sub_carrier hc)))⟩

private theorem outside_disjoint {v : Nodes} {cs : List Nodes} {rest bank : Edges}
    (hg : IsGraph (v \ carriers cs) rest) (hb : bank = inner bank cs) : Disjoint rest bank := by
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hr he
    have ein : s(x,y) ∈ inner bank cs := hb ▸ he
    obtain ⟨c, hc, hxy⟩ := Enrich.mem_inner.mp ein
    exact (Finset.mem_sdiff.mp (hg hr).1).2 (Local.sub_carrier hc (Local.mem_internal.mp hxy).2.1)

private theorem empty_of_no_cut {v : Nodes} {e : Edges} (hg : IsGraph v e)
    (hc : cut e v v = ∅) : e = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z
  induction z using Sym2.inductionOn with
  | _ x y =>
    intro he
    have hcut : s(x,y) ∈ cut e v v := Local.mem_internal.mpr ⟨he, (hg he).1, (hg he).2.1⟩
    rw [hc] at hcut
    exact Finset.notMem_empty _ hcut

end Porter

/-- A port sketch and the proved plain-core router give sparse compression at linear fee. -/
theorem porterSolver_of_sketch (ps : PortSketch) : PorterSolver := by
  classical
  refine ⟨100, ?_⟩
  intro v bank active rest cs q N S h hgb hga hgr F hbank hd hcut hinner hq hN hM
  by_cases empty : cs = []
  · -- No cores and no outside-to-outside active edges: the quotient is precisely the rest.
    have hS : S = ∅ := by simp [S, empty, carriers]
    have out : v \ S = v := by simp [hS]
    have ha : active = ∅ := Porter.empty_of_no_cut hga (by simpa only [out] using hcut)
    refine ⟨v, rest, by simpa only [out] using hgr, ?_, ?_, ?_, by omega, ?_⟩
    · simp [N, hS]
    · simp [out, N]
    · simp [out]
    · intro p hp
      refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
      · intro z hz; simp [nbrs]
      · simpa [ha, hS] using hp
  · obtain ⟨hk, hmass⟩ := Porter.core_count_mass (by omega : 0 < q) hgb F empty
    let U := N/q^8
    have hU : 1 ≤ U := (by omega : 1 ≤ q).trans (Porter.unit_large hq hN)
    have cores (c : Nodes) (hc : c ∈ cs) : c ⊆ v ∧ c.Nonempty :=
      ⟨F.sub c hc, Finset.card_pos.mp ((by decide : 0 < 2).trans_le (F.two c hc))⟩
    obtain ⟨H, w, f, hH, hgf, hw, hf, lift⟩ :=
      ps v cs active rest U U hga hgr F.pairwise_disjoint cores hinner hU
    have B := Porter.budgets hq hN hM hk hH hmass
    have saved : 2*(H+cs.length) ≤ S.card := B.saved
    have extra : H+cs.length ≤ N/q^3 := B.extra
    have split : (v \ S).card + S.card = N :=
      Finset.card_sdiff_add_card_eq_card (Enrich.carriers_subset F)
    change w.card ≤ (v \ S).card + H + cs.length at hw
    refine ⟨w, f, hgf, by omega, by omega, ?_, hf, ?_⟩
    · exact (Nat.mul_le_mul_right U (show w.card - (v \ S).card - cs.length ≤ H by omega)).trans hH
    · intro p hp
      obtain ⟨P⟩ := lift p hp
      have disj : Disjoint (rest ∪ active) bank :=
        Finset.disjoint_union_left.mpr ⟨Porter.outside_disjoint hgr hbank, hd⟩
      have rooms (j : Hole) (hj : PlainHoles cs j) :
          j.dom ⊆ v ∧ Routes j.dom bank j.allow (N/q^3) (q^3) := by
        obtain ⟨hc, ha⟩ := hj
        rw [ha]
        exact ⟨F.sub _ hc, plainRouter v j.dom bank q hgb (F.sub _ hc) (F.two _ hc)
          (F.expansion _ hc) hq hN⟩
      obtain ⟨used, sub, deg, parts⟩ := P.solve disj rooms B.cap_pos
        (B.ban.trans (Nat.div_le_self ..)) B.incidence B.degree
      exact ⟨used, sub, fun z hz => (deg z hz).trans B.final_degree,
        hasParts_mono parts (Nat.add_le_add_left B.fee p)⟩

end E184
