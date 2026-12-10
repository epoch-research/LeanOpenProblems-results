import Submission.E713.PHSThin

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Peak hosts at the prescribed dip orders

At each order maximize over thin, capped, prism-free graphs with edge count
at most the peak target. For every strictly smaller coefficient, exact thin
budgets and `Prunes` give competitors eventually exceeding that coefficient.
The maximizers therefore converge to the peak, with no change of indices.
-/

noncomputable section
open Finset SimpleGraph Filter Topology
open scoped Classical
namespace Erdos713Partial.Prism
namespace PHS

private def Fits {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  J.Free G ∧ (Dmax G : ℝ) ≤ (n:ℝ)^(1/2+1/100:ℝ) ∧
    (umax G : ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ) ∧ (G.edgeFinset.card : ℝ) ≤ peak*(n:ℝ)^(3/2:ℝ)

private lemma empty_fits (n : ℕ) : Fits (⊥ : SimpleGraph (Fin n)) := by
  have hd : Dmax (⊥ : SimpleGraph (Fin n)) = 0 := Nat.eq_zero_of_le_zero
    (Finset.sup_le fun v _ ↦ by simp [degree])
  have hu : umax (⊥ : SimpleGraph (Fin n)) = 0 := Nat.eq_zero_of_le_zero
    (Finset.sup_le fun p _ ↦ by simp [code])
  have he : (fun G : SimpleGraph (Fin n) ↦ G.edgeFinset.card) ⊥ = 0 := by
    convert! (show (⊥ : SimpleGraph (Fin n)).edgeFinset.card = 0 by simp)
  refine ⟨free_bot prism_ne_bot, ?_, ?_, ?_⟩
  · rw [hd, Nat.cast_zero]; positivity
  · rw [hu, Nat.cast_zero]; positivity
  · have hz : ((fun G : SimpleGraph (Fin n) ↦ G.edgeFinset.card) ⊥ : ℝ) = 0 := by
      exact_mod_cast he
    exact hz.trans_le (mul_nonneg peak_pos.le (by positivity))

private lemma best (n : ℕ) : ∃ G : SimpleGraph (Fin n), Fits G ∧
    ∀ H : SimpleGraph (Fin n), Fits H → H.edgeFinset.card ≤ G.edgeFinset.card := by
  obtain ⟨G,hG,hm⟩ := (univ.filter (Fits (n := n))).exists_max_image
    (fun G ↦ G.edgeFinset.card) ⟨⊥, mem_filter.mpr ⟨mem_univ _, empty_fits n⟩⟩
  exact ⟨G,(mem_filter.mp hG).2,fun H hH ↦ hm H (mem_filter.mpr ⟨mem_univ _, hH⟩)⟩

private lemma lower_candidate (hc : FullClaim) (pr : Prunes) {b : ℝ} (hb : b < peak) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), Fits G ∧
      b*(n:ℝ)^(3/2:ℝ) < (G.edgeFinset.card : ℝ) := by
  obtain ⟨t,hbt,htp⟩ := exists_between (max_lt hb peak_pos)
  have ht : 0 < t := (le_max_right b 0).trans_lt hbt
  have htb : b < t := (le_max_left b 0).trans_lt hbt
  let ε := (t-b)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr htb)
  have grow : Tendsto (fun n : ℕ ↦ (n:ℝ)^(3/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [exact_subpeak hc ht htp, pr ε hε, grow.eventually (eventually_ge_atTop (1/ε))]
    with n thin prune large
  obtain ⟨H,free,hD,he⟩ := thin
  obtain ⟨G,hGH,hcap,cost⟩ := prune H free hD
  have hd : Dmax G ≤ Dmax H := Finset.sup_mono_fun fun _ _ ↦ degree_le_of_le hGH
  have leH : G.edgeFinset.card ≤ H.edgeFinset.card := card_le_card (edgeFinset_mono hGH)
  have under : (G.edgeFinset.card : ℝ) ≤ t*(n:ℝ)^(3/2:ℝ) :=
    (Nat.cast_le.mpr (leH.trans_eq he)).trans (Nat.floor_le (by positivity))
  refine ⟨G, ⟨fun h ↦ free (h.trans (IsContained.of_le hGH)), (Nat.cast_le.mpr hd).trans hD,
    hcap, under.trans (mul_le_mul_of_nonneg_right htp.le (by positivity))⟩, ?_⟩
  have round : t*(n:ℝ)^(3/2:ℝ) < (H.edgeFinset.card : ℝ)+1 := by
    rw [he]; exact Nat.lt_floor_add_one _
  have gap : b*(n:ℝ)^(3/2:ℝ) + 2*ε*(n:ℝ)^(3/2:ℝ) = t*(n:ℝ)^(3/2:ℝ) := by
    dsimp only [ε]; ring
  linarith only [round, gap, cost, (div_le_iff₀ hε).mp large]

end PHS

/-- A single sequence with the exact prescribed orders. Maximization is what
allows all positive pruning tolerances to be used for the same sequence. -/
theorem hosts_of_claim (hc : FullClaim) (pr : Prunes) :
    ∃ hs : Hosts, AtPeak hs ∧ Thin hs ∧ Capped hs ∧ ∀ i, hs.n i = dipOrder i := by
  choose G good maximal using PHS.best
  let hs : Hosts := ⟨dipOrder, tendsto_dipOrder_atTop, fun i ↦ G (dipOrder i),
    fun i ↦ (good (dipOrder i)).1⟩
  refine ⟨hs, ?_, .of_forall (fun i ↦ (good (dipOrder i)).2.1),
    .of_forall (fun i ↦ (good (dipOrder i)).2.2.1), fun _ ↦ rfl⟩
  suffices allOrders : Tendsto (fun n : ℕ ↦ ((G n).edgeFinset.card : ℝ)/(n:ℝ)^(3/2:ℝ))
      atTop (𝓝 PHS.peak) from allOrders.comp tendsto_dipOrder_atTop
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [PHS.lower_candidate hc pr hb, eventually_gt_atTop (0:ℕ)] with n h hn
    obtain ⟨H,fit,he⟩ := h
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mpr
      (he.trans_le (Nat.cast_le.mpr (maximal n H fit)))
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mpr (good n).2.2.2).trans_lt hb

end Erdos713Partial.Prism
