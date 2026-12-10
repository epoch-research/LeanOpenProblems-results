import Submission.Proof.StaticPayoffGraph
import Submission.Proof.StaticPayoffCircles
import Submission.Proof.StaticPayoffRates
import Submission.Proof.MinorExtractStatic

/-! # Ordinary two-carrier payoff with the third witness free -/
namespace StaticPayoff
noncomputable section
open Finset MesoPack MateGate MinorExtract PacketBlock PacketBlock.Velocity
open scoped Classical

/-- The requested two slots are the measured endpoints; the remaining slot
is the physical pivot. No wall or marginal bound is imposed on it. -/
theorem slot_layout (T : Table) (i j : Fin 3) (ne : i ≠ j) :
    ∃ M : Layout T, M.left = (fun z ↦ T.w z i) ∧ M.right = (fun z ↦ T.w z j) := by
  have third : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ u : Fin 3, u=k ∨ u=i ∨ u=j := by
    fin_cases i <;> fin_cases j <;> first | contradiction | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
  obtain ⟨k,ki,kj,all⟩ := third
  refine ⟨⟨fun z ↦ T.w z k, fun z ↦ T.w z i, fun z ↦ T.w z j, ?_,?_⟩,rfl,rfl⟩
  · intro z _; ext p; simp only [Table.key,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨u,rfl⟩; rcases all u with rfl|rfl|rfl <;> tauto
    · rintro (rfl|rfl|rfl); exact ⟨k,rfl⟩; exact ⟨i,rfl⟩; exact ⟨j,rfl⟩
  · intro z hz; exact ⟨(T.distinct z hz).ne ki,(T.distinct z hz).ne kj,(T.distinct z hz).ne ne⟩

def wallBudget (d : ℕ) := (9+2*d)*max 2 d

/-- A power on actual doubly captured site keys outside at most `d` centers.
The exceptional list is chosen from the walls alone, before table and slots. -/
theorem wall_power {d : ℕ} (P Q : PlanePoly) (hp : P ≠ 0) (dp : P.totalDegree ≤ d) (hq : Q ≠ 0) (dq : Q.totalDegree ≤ d) :
    ∃ E : Finset ℂ, E.card ≤ d ∧ ∀ (T : Table) (i j : Fin 3), i ≠ j → 0 < T.pins.card →
      ((hits T i j P Q) \ E).card^H ≤ (graphPrice (wallBudget d))^H*T.pins.card^(2*H-14) := by
  obtain ⟨E,de,safe⟩ := excluded_centers P Q hp dp hq dq
  choose f ha hd he using wall_format P Q E de dp dq
  refine ⟨E,de,?_⟩; intro T i j ne hn
  obtain ⟨M,hl,hr⟩ := slot_layout T i j ne
  let S := hits T i j P Q \ E
  have sub : S ⊆ T.sites := (sdiff_subset).trans (filter_subset ..)
  apply label_power (v := Fin 6 × Bool) (by decide) M hn pt pt (Function.LeftInverse.injective cx_pt).injOn
    (Function.LeftInverse.injective cx_pt).injOn _ (fun c ↦ present _ (f c) (he c))
    (fun c ↦ (tests_bound _).trans (Nat.mul_le_mul (ha c) (hd c))) (fun c ↦ both (wall_both P Q E dp dq safe c)) S sub
  intro z hz; obtain ⟨hit,hn⟩ := mem_sdiff.mp hz; obtain ⟨hz,p,q⟩ := mem_filter.mp hit
  obtain ⟨pc,qc,_⟩ := M.distinct z hz; obtain ⟨hc,ha,hb⟩ := M.units z hz
  exact ⟨pc.symm,qc.symm,hl ▸ p,hr ▸ q,z,hn,hc,ha,hb⟩

/-- Full two-wall count (one nominated triple per distinct center). -/
theorem wall_count {d : ℕ} (P Q : PlanePoly) (hp : P ≠ 0) (dp : P.totalDegree ≤ d) (hq : Q ≠ 0) (dq : Q.totalDegree ≤ d)
    (T : Table) (i j : Fin 3) (ne : i ≠ j) (hn : 0 < T.pins.card) :
    ((hits T i j P Q).card : ℝ) ≤ (graphPrice (wallBudget d) + (d:ℝ))*(T.pins.card:ℝ)^(2-sigma) := by
  obtain ⟨E,de,bill⟩ := wall_power P Q hp dp hq dq
  have r := real_of_power (scale_ge k0) (bill T i j ne hn)
  have c : (hits T i j P Q).card ≤ ((hits T i j P Q) \ E).card + d := card_le_card_sdiff_add_card.trans (Nat.add_le_add_left de _)
  have one : 1 ≤ (T.pins.card:ℝ)^(2-sigma) := Real.one_le_rpow (by exact_mod_cast hn) (by linarith only [sigma_le_half])
  exact (Nat.cast_le.mpr c : ((hits T i j P Q).card:ℝ) ≤ _).trans (by
    rw [Nat.cast_add,add_mul]; exact add_le_add r (le_mul_of_one_le_right (Nat.cast_nonneg _) one))

theorem poor_carriers (d : ℕ) : PoorCarriers d := by
  intro L hL; have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  let A := graphPrice (wallBudget d) + (d:ℝ)
  obtain ⟨N,hN⟩ := density_threshold A (inv_pos.mpr lp)
  refine ⟨max N 1,?_⟩; intro T hn i j ne P Q hp dp hq dq
  have npos : 0 < T.pins.card := by omega
  have h := (relative_of_count npos (wall_count P Q hp dp hq dq T i j ne npos)).trans (hN _ (by omega))
  have b := (div_le_iff₀ (by positivity : 0 < (T.pins.card:ℝ)^2)).mp h
  have u := mul_le_mul_of_nonneg_left b lp.le
  rw [← mul_assoc,mul_inv_cancel₀ lp.ne',one_mul] at u; exact_mod_cast u

theorem ordinary_sparse : HeightCalibrate.Physical.OrdinarySparse := (poor_carriers 2).calibration le_rfl

end
end StaticPayoff
