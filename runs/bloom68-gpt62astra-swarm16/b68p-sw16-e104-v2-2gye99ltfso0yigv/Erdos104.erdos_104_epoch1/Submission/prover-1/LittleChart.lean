import Submission.LittleGraph
import Submission.LittleRealBase
import Submission.ArcCharts

/-! Finite-height capture. -/
set_option linter.style.openClassical false

noncomputable section
open Finset
open scoped Classical
namespace Erdos104.LittleDrawing
open LittleTiles ArcCharts
variable {E V : Type*} {T H : Finset E} {P : Finset V} {w : E → Fin 3 → V}

private lemma cover_slots (i j k l : Fin 3) : i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by
  decide +revert

theorem real_chart (d : Drawing ℝ P T w) {K : ℕ} (hK : 1 ≤ K) (hn : 24*K ≤ P.card)
    (hd : P.card^2 ≤ K*T.card) : ∃ H ⊆ T, P.card^2 ≤ RoleBins.coeff K * H.card ∧
      Nonempty (ClockChart H P w P.card 8) := by
  obtain ⟨p,q,a,ha,ha1,hx,hq,hu⟩ := d.chart_copy
  have hex (e) (he : e ∈ T) (i) :=
    exists_sheet_of_unit (p (w e i)) (q e) (hu e he i).1 (hu e he i).2
  let s (e) (i) := if h : e ∈ T then (hex e h i).choose else false
  have hsign (e) (i) (he : e ∈ T) : g a (p (w e i)) (s e i) (q e).1 = (q e).2 := by
    simp only [s,dif_pos he]; exact (hex e he i).choose_spec
  obtain ⟨b⟩ := RoleBins.exists_selection P T w (fun v => (p v).1) s K hK hn hd
    d.slots_inj d.slots_mem (fun _ hp _ hq hne => d.pair_cap hp hq hne) hx
  let tag (v : V) : Bool := if v ∈ b.C then b.third else b.common
  let f (v : V) : ℝ → ℝ := g a (p v) (tag v)
  have tA {v} (hv : v ∈ b.A) : tag v = b.common := if_neg (disjoint_left.mp b.disjoint_AC hv)
  have tB {v} (hv : v ∈ b.B) : tag v = b.common := if_neg (disjoint_left.mp b.disjoint_BC hv)
  have hit (e) (he : e ∈ b.T') (v) (hv : v ∈ supp w e) : f v (q e).1 = (q e).2 := by
    obtain ⟨l,rfl⟩ := mem_supp.mp hv
    have hh := hsign e l (b.T'_subset he)
    obtain ⟨hA,hB,hC,si,sj,sk⟩ := b.tagged he
    dsimp only [f]; convert hh using 2
    rcases cover_slots b.i b.j b.k l b.i_ne_j b.i_ne_k b.j_ne_k with rfl | rfl | rfl
    · exact (tA hA).trans si.symm
    · exact (tB hB).trans sj.symm
    · exact (if_pos hC).trans sk.symm
  have self (e : E) (l : Fin 3) : w e l ∈ supp w e := mem_supp.mpr ⟨l,rfl⟩
  have ord : ∀ v ∈ b.A, ∀ u ∈ b.B, StrictAnti fun t => f v t - f u t := by
    intro v hv u huu
    dsimp only [f]; rw [tA hv, tB huu]
    cases hs : b.common with
    | true => exact strictAnti_upper_sub ha ha1 (b.order_true hs hv huu)
    | false => simpa only [neg_sub] using (strictMono_lower_sub ha ha1 (b.order_false hs hv huu)).neg
  refine ⟨b.T', b.T'_subset, b.density, graph_chart P b.T' w q b.A b.B f
    b.A_subset b.B_subset (hq.mono b.T'_subset) (fun e he => d.slots_mem e (b.T'_subset he))
    (fun v _ => continuous_g ha ha1 (p v) (tag v)) ord
    (fun e he => ⟨w e b.i,(b.tagged he).1,hit e he _ (self e b.i)⟩)
    (fun e he => ⟨w e b.j,(b.tagged he).2.1,hit e he _ (self e b.j)⟩)
    (fun e he i => hit e he _ (self e i)) ?_⟩
  intro v hv u hu huv
  have hup : u ∈ P := hu.elim (fun h => b.A_subset h) (fun h => b.B_subset h)
  have hx' : (p u).1 ≠ (p v).1 := fun h => huv (hx hup hv h).symm
  exact ⟨crossingTimes ha ha1 (p u) (p v) hx' (tag u) (tag v), card_crossingTimes_le ..,
    fun z eq => (mem_crossingTimes_iff ..).mpr eq⟩

def siteFactor (K : ℕ) : ℕ := 16*RoleBins.coeff K*9 + 24*K + 1

def massFactor (K : ℕ) : ℕ := 16*RoleBins.coeff K + K + 1

theorem localize_real (d : Drawing ℝ P T w) {K n r : ℕ} (hK : 1 ≤ K) (hn : P.card ≤ n)
    (hd : n^2 ≤ K*T.card) (hr : 0 < r) (hrn : r ≤ n) :
    Nonempty (Packet T w r (siteFactor K) (massFactor K)) := by
  by_cases easy : P.card ≤ siteFactor K * r
  · obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (s:=T) (min_le_left T.card (r^2))
    refine ⟨⟨S,hS,?_, hc.le.trans (min_le_right ..), ?_⟩⟩
    · apply le_trans _ easy; apply card_le_card
      intro v hv; obtain ⟨e,he,i,rfl⟩ := mem_participants.mp hv
      exact d.slots_mem _ (hS he) i
    · rw [hc]; have hD : K ≤ massFactor K := by unfold massFactor; omega
      have hD1 : 1 ≤ massFactor K := hK.trans hD
      rcases le_total T.card (r^2) with h | h
      · rw [min_eq_left h]; exact (Nat.pow_le_pow_left hrn 2).trans (hd.trans (Nat.mul_le_mul_right _ hD))
      · rw [min_eq_right h]; simpa only [one_mul] using Nat.mul_le_mul_right (r^2) hD1
  · have hfac : 24*K ≤ siteFactor K := by unfold siteFactor; omega
    have hfac1 : 1 ≤ siteFactor K := by unfold siteFactor; omega
    have hp : 24*K ≤ P.card := by
      have hh := Nat.mul_le_mul_left (siteFactor K) (show 1 ≤ r from hr); rw [mul_one] at hh; omega
    have hrp : r ≤ P.card := by
      have hh := Nat.mul_le_mul_right r hfac1; rw [one_mul] at hh; omega
    obtain ⟨H,hH,hm,⟨A⟩⟩ := real_chart d hK hp ((Nat.pow_le_pow_left hn 2).trans hd)
    obtain ⟨p⟩ := A.localize hm hr hrp
    have hs : 16*RoleBins.coeff K*(8+1) ≤ siteFactor K := by unfold siteFactor; omega
    have hm : 16*RoleBins.coeff K ≤ massFactor K := by unfold massFactor; omega
    exact ⟨⟨p.marks, p.sub.trans hH,p.sites_le.trans (Nat.mul_le_mul_right r hs),p.marks_le,
      p.mass.trans (Nat.mul_le_mul_right _ hm)⟩⟩

end Erdos104.LittleDrawing
