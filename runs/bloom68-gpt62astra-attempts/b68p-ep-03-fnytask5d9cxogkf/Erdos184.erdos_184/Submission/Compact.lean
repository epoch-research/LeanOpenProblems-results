import Submission.BandGoals
import Submission.OrderShave
import Submission.Shave
import Submission.PathBound
import Submission.IncBound
import Submission.Port

/-!
# Paying a compact band

After shaving, freeze the edges internal to the heavy set. Pay for edges from very
heavy vertices to its complement by the one-sided incidence bound. The remaining
graph has bounded degree; close its edges off the hubs using the owners' ports.
-/
namespace EG.Bands
open Finset OrderTools
universe u

variable {V : Type u} [DecidableEq V]

private theorem avoids_untouched (E : Ed V) (H : Finset V) :
    Port.Avoids (E \ touching E H) H := by
  intro v w h
  obtain ⟨he, hn⟩ := mem_sdiff.mp h
  exact ⟨fun hv => hn (mem_touching.mpr ⟨he, .inl hv⟩),
    fun hw => hn (mem_touching.mpr ⟨he, .inr hw⟩)⟩

variable [Fintype V]

private theorem degree_mono {E G : Ed V} (h : E ⊆ G) (v : V) :
    (nbr E v).card ≤ (nbr G v).card :=
  card_le_card fun _ hw => mem_nbr.mpr (h (mem_nbr.mp hw))

/-- Starting from the shaved graph, partition into the frozen edges `F`,
the bounded-degree remainder `R`, and the paid high-to-low incidences. -/
private theorem condition (S : Finset V) (G : Ed V) {x : ℕ} (hx : 2 ≤ x)
    (hon : On G S) (hm : G.card ≤ S.card * x) :
    ∃ (P : Finset V) (F R : Ed V), F ⊆ G ∧ On F P ∧ P.card * x ≤ 2 * S.card ∧
      R ⊆ G \ F ∧ Pay ((G \ F) \ R) (144 * S.card) ∧ ∀ v, (nbr R v).card ≤ x^16 := by
  let P := heavy G univ (x^2)
  let Y := heavy G univ (x^16)
  have hx0 : 0 < x := by omega
  have cap (d : ℕ) : d * (heavy G univ d).card ≤ (2 * S.card) * x :=
    (heavy_bound G univ d).trans ((Nat.mul_le_mul_left 2 hm).trans_eq (Nat.mul_assoc ..).symm)
  have hP : P.card * x ≤ 2 * S.card := by
    apply Nat.le_of_mul_le_mul_right ?_ hx0
    calc P.card * x * x = x^2 * P.card := by ring
         _ ≤ _ := cap (x^2)
  have hY : (x^2)^5 * Y.card ≤ 2 * S.card := by
    apply Nat.le_of_mul_le_mul_right ?_ hx0
    calc (x^2)^5 * Y.card * x = x^11 * Y.card := by ring
         _ ≤ x^16 * Y.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hx0 (by decide))
         _ ≤ _ := cap (x^16)
  have hYP : Y ⊆ P := fun v hv => mem_filter.mpr ⟨mem_univ v,
    lt_of_le_of_lt (Nat.pow_le_pow_right hx0 (by decide : 2 ≤ 16)) (mem_filter.mp hv).2⟩
  let F := inside G P
  let L := G \ F
  let B := touching L Y
  have hB : B ⊆ L := filter_subset ..
  have hL : L ⊆ G := sdiff_subset
  have between : Between B (S \ P) Y := by
    intro v w he
    obtain ⟨hvw, hy⟩ := mem_touching.mp he
    obtain ⟨hed, hf⟩ := mem_sdiff.mp hvw
    obtain ⟨hv, hw⟩ := hon v w hed
    rcases hy with hy | hy
    · exact .inr ⟨mem_sdiff.mpr ⟨hw, fun hp => hf (mem_inside.mpr ⟨hed, hYP hy, hp⟩)⟩, hy⟩
    · exact .inl ⟨mem_sdiff.mpr ⟨hv, fun hp => hf (mem_inside.mpr ⟨hed, hp, hYP hy⟩)⟩, hy⟩
  have rows (v : V) (hv : v ∈ S \ P) : (nbr B v).card ≤ x^2 :=
    (degree_mono (hB.trans hL) v).trans (le_of_not_gt fun h =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, h⟩))
  have paid := incBound_five (S \ P) Y B (x^2) (hx.trans (Nat.le_self_pow (by decide) _))
    (sdiff_disjoint.mono_right hYP) between rows
  refine ⟨P, F, L \ B, filter_subset .., inside_on G P, hP, sdiff_subset, ?_, ?_⟩
  · change Pay (L \ (L \ B)) _
    rw [Finset.sdiff_sdiff_eq_self hB]
    apply paid.mono
    have : (S \ P).card ≤ S.card := card_le_card sdiff_subset
    omega
  · intro v
    by_cases hv : v ∈ Y
    · have hz : nbr (L \ B) v = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun w hw => (avoids_untouched L Y v w (mem_nbr.mp hw)).1 hv)
      simp [hz]
    · exact (degree_mono (sdiff_subset.trans hL) v).trans (le_of_not_gt fun h =>
        hv (mem_filter.mpr ⟨mem_univ v, h⟩))

/-- Each edge incident to a hub occurs in at least one of its neighbour lists. -/
private theorem touching_card (R : Ed V) (H : Finset V) {d : ℕ}
    (hd : ∀ v, (nbr R v).card ≤ d) : (touching R H).card ≤ d * H.card := by
  have sub : touching R H ⊆ IncTools.rowGraph H (nbr R) := by
    intro e he
    induction e using Sym2.ind with | h v w =>
      obtain ⟨hed, hv | hw⟩ := mem_touching.mp he
      · exact mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨w, mem_nbr.mpr hed, rfl⟩⟩
      · exact mem_biUnion.mpr ⟨w, hw, mem_image.mpr
          ⟨v, mem_nbr.mpr (Sym2.eq_swap ▸ hed), Sym2.eq_swap⟩⟩
  exact (card_le_card sub).trans ((IncTools.rowGraph_card H (nbr R) d (fun v _ => hd v)).trans_eq
    (Nat.mul_comm ..))

/-- Absorb the singleton and port charges into one quartic hub allowance. -/
private theorem compact_cost (A a d r : ℕ) (hd : 2 ≤ d) :
    A*a + ((144*a + d*r) + ((2+7)*a + (d+2)^3*r)) ≤ (A+153)*(a + d^4*r) := by
  have hc : (d+2)^3 ≤ 8*d^4 := calc
    (d+2)^3 ≤ (2*d)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*d^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega) (by decide))
  have hh : d + (d+2)^3 ≤ (A+153)*d^4 := calc
    _ ≤ d^4 + 8*d^4 := Nat.add_le_add (Nat.le_self_pow (by decide) d) hc
    _ = 9*d^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  calc _ = (A+153)*a + (d + (d+2)^3)*r := by ring
       _ ≤ (A+153)*a + ((A+153)*d^4)*r := Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
       _ = _ := by ring

/-- All payments on one compact band, with only the heavy-heavy edges deferred. -/
theorem exists_compactPay : ∃ C, CompactPay.{u} C := by
  obtain ⟨A, shave⟩ := exists_shave_of_exists_orderShave.{u}
    (exists_orderShave_of_exists_pathBound exists_pathBound) 1024
  refine ⟨A+153, ?_⟩
  intro V _ _ S W H E i g hs hon hW hits hm dis hg
  have hx : 2 ≤ t i := (by decide : 2 ≤ 1024).trans (Nat.le_self_pow (Nat.two_pow_pos i).ne' _)
  obtain ⟨G, hG, pShave, hsize⟩ := shave S E (t i) hx hs hon hm
  obtain ⟨P, F, R, hF, onF, cardP, hR, pInc, deg⟩ :=
    condition S G hx (fun v w he => hon v w (hG he)) hsize
  let B := touching R H
  let Q := R \ B
  have hB : B ⊆ R := filter_subset ..
  have hQ : Q ⊆ R := sdiff_subset
  have hQE : Q ⊆ E := hQ.trans (hR.trans (sdiff_subset.trans hG))
  obtain ⟨U, ledger, pPort⟩ := compact_edge_closure pathBound_two S W H Q (D i) g
    (fun v he => hs v (hQE he)) (fun v w he => hon v w (hQE he)) hW
    (fun v w he => hits v w (hQE he)) (avoids_untouched R H)
    (fun v _ => (degree_mono hQ v).trans (deg v))
    (fun w hw => (hg w (mem_sdiff.mp hw).1).1) (fun w hw => (hg w (mem_sdiff.mp hw).1).2)
  have hU : U ⊆ Port.fanPool W g :=
    ledger.2.1.trans (biUnion_subset_biUnion_of_subset_left _ sdiff_subset)
  have hEU : Disjoint E U := dis.mono_right hU
  have hLU : Disjoint (G \ F) U := hEU.mono_left (sdiff_subset.trans hG)
  have pHub : Pay (R \ Q) (D i * H.card) := by
    change Pay (R \ (R \ B)) _
    rw [Finset.sdiff_sdiff_eq_self hB]
    exact (Pay.singles B).mono (touching_card R H deg)
  -- Within G \ F, everything except Q was paid before port closure.
  have pBefore := ShaveTools.pay_chain hR hQ pInc pHub
  have pLocal := pBefore.add pPort (disjoint_union_right.mpr ⟨sdiff_disjoint, hLU.mono_left sdiff_subset⟩)
  rw [← union_assoc, sdiff_union_of_subset (hQ.trans hR)] at pLocal
  have pAll := pShave.add pLocal (disjoint_union_right.mpr
    ⟨sdiff_disjoint.mono_right sdiff_subset, hEU.mono_left sdiff_subset⟩)
  rw [← union_assoc, sdiff_union_sdiff_cancel hG hF] at pAll
  exact ⟨P, F, U, hF.trans hG, onF, cardP, hU, pAll.mono (compact_cost A S.card (D i) H.card
    (hx.trans (Nat.le_self_pow (by decide : (16 : ℕ) ≠ 0) _)))⟩

end EG.Bands
