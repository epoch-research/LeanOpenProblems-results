import Submission.HubLightColor
import Submission.HubLightShadow

/-! The light-box inequality for the two-hub transfer. -/
namespace Hub
open SimpleGraph Finset Light
variable {I E : Type}

/-- Count the light paths of length `m+3` by their ordered hubs. The only
extremal-number input concerns ordinary copies in graphs on at most `2*Δ`
vertices. No regularity or bipartiteness of the host is required. -/
theorem light_box [Fintype I] [Fintype E] (D : Diagram I E) (hc : D.graph.Connected) (m L : ℕ) :
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ A : ℕ),
      (∀ v, G.degree v ≤ Δ) → (∀ N ≤ 2*Δ, extremalNumber N D.graph ≤ A) →
      ¬ Nonempty (Placement G D m) → ∀ F : Family V, Valid F G → Hered F → Bounded F (m+2) L →
      (F (m+3)).card ≤ C*(Fintype.card V)^2*A := by
  classical
  refine ⟨5^(m+4) * packCost m L, ?_⟩
  intro V _ G _ Δ A hΔ hA avoid F hv hh hb
  obtain ⟨c,hc'⟩ := select_colors (n := m+4) (F (m+3)) (fun p hp => (hv _ p hp).1) (word m)
  let P := (F (m+3)).filter fun p => ∀ i, c (p i) = word m i
  have keep : (F (m+3)).card ≤ 5^(m+4) * P.card := by
    rw [show Fintype.card Layer = 5 by decide] at hc'
    refine hc'.trans_eq ?_
    congr 2
    ext p; simp [P]
  have box (h : V × V) : (P.filter fun p => hubs p = h).card ≤ A * packCost m L := by
    let Q := P.filter fun p => hubs p = h
    have hQ (p) (hp : p ∈ Q) : p ∈ F (m+3) ∧ hubs p = h := by
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact ⟨(mem_filter.mp hp).1,he⟩
    obtain ⟨T,hT,hsingle,hdis,hcost⟩ := exists_packed hh hb Q h hQ
    have hsize : T.card ≤ A := packed_card_le hc hΔ hA avoid T h c
      (fun p hp => hv _ _ (hQ p (hT hp)).1) (fun p hp => (hQ p (hT hp)).2)
      (fun _ hp => (mem_filter.mp (mem_filter.mp (hT hp)).1).2) hsingle hdis
    exact hcost.trans (Nat.mul_le_mul_right _ hsize)
  have count : P.card ≤ (Fintype.card V)^2 * (A * packCost m L) := calc
    _ = ∑ h : V × V, (P.filter fun p => hubs p = h).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ (univ : Finset (V × V)).card * (A * packCost m L) := univ.sum_le_card_nsmul _ _ (fun h _ => box h)
    _ = _ := by simp [Fintype.card_prod,pow_two]
  exact keep.trans ((Nat.mul_le_mul_left _ count).trans_eq (by ring))

end Hub
