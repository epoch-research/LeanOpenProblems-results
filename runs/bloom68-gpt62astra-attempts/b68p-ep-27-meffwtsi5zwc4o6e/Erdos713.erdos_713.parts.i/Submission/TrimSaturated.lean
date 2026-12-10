import Submission.FrameMoments

/-! A maximal degree-capped spanning subgraph. Every lost edge touches a vertex
at the cap; charging such edges gives deterministic thinning. -/
namespace E713.Trim
open Finset SimpleGraph E713.Frame
noncomputable section
variable {X : Type*} [Fintype X]

private theorem cap_add_edge {H : SimpleGraph X} {D : ℕ} {x y : X} (hne : x ≠ y)
    (cap : ∀ z, deg H z ≤ D) (hx : deg H x < D) (hy : deg H y < D) :
    ∀ z, deg (H ⊔ edge x y) z ≤ D := by
  classical
  intro z
  have hd : deg (H ⊔ edge x y) z ≤ deg H z + 1 := by
    let t := if z = x then y else x
    have h : nb (H ⊔ edge x y) z ⊆ insert t (nb H z) := by
      intro w hw
      rcases (in_nb _).mp hw with ha | he
      · exact mem_insert_of_mem ((in_nb _).mpr ha)
      · rcases ((edge_adj _ _ _ _).mp he).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [t,Ne.symm hne]
    exact (card_le_card h).trans (card_insert_le _ _)
  by_cases ex : z = x
  · subst z; omega
  by_cases ey : z = y
  · subst z; omega
  refine (card_le_card (t := nb H z) ?_).trans (cap z)
  intro w hw
  rcases (in_nb _).mp hw with ha | he
  · exact (in_nb _).mpr ha
  · rcases ((edge_adj _ _ _ _).mp he).1 with h | h
    · exact False.elim (ex h.1)
    · exact False.elim (ey h.1)

private theorem loss_of_cover (G H : SimpleGraph X) (S : Finset X)
    (h : ∀ x y, G.Adj x y → ¬H.Adj x y → x ∈ S ∨ y ∈ S) :
    arcs G ≤ arcs H + 2*(∑ x ∈ S, deg G x) := by
  classical
  let cut (x y : X) := if x ∈ S then edgeBit G x y else 0
  have pt (x y : X) : edgeBit G x y ≤ edgeBit H x y + cut x y + cut y x := by
    by_cases a : G.Adj x y
    · by_cases b : H.Adj x y
      · simp only [edgeBit,a,b,if_true]; omega
      · rcases h x y a b with hx | hy
        · simp [edgeBit,cut,a,hx,b]
        · simp [edgeBit,cut,a,a.symm,hy,b]
    · simp [edgeBit,a]
  have hc (x : X) : ∑ y, cut x y = if x ∈ S then deg G x else 0 := by
    dsimp [cut]; split_ifs <;> simp [sum_bit]
  have hs := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => pt x y
  simp only [sum_add_distrib,sum_bit,hc] at hs
  rw [sum_comm (f := fun x y => cut y x)] at hs
  simp only [hc, ← sum_filter, filter_mem_eq_inter, univ_inter] at hs
  simpa only [arcs,deg,two_mul,add_assoc] using hs

/-- Saturated vertices account for every omitted edge and there are at most
`arcs H / D` of them. No regularity or randomness is needed. -/
theorem saturated_cap (G : SimpleGraph X) (D : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (degree : ∀ x, (deg G x : ℝ) ≤ Δ) :
    ∃ H : SimpleGraph X, H ≤ G ∧ (∀ x, deg H x ≤ D) ∧
      (D:ℝ) * ((arcs G:ℝ) - arcs H) ≤ 2*Δ*arcs H := by
  classical
  let P (H : SimpleGraph X) := H ≤ G ∧ ∀ x, deg H x ≤ D
  have hb : P ⊥ := ⟨bot_le, fun x => by simp [deg,nb]⟩
  obtain ⟨H,inst,hm⟩ := (exists_isExtremal_iff_exists P).mpr ⟨⊥,hb⟩
  obtain ⟨sub,cap⟩ := hm.prop
  let S := univ.filter fun x => deg H x = D
  have cover (x y : X) (a : G.Adj x y) (b : ¬H.Adj x y) : x ∈ S ∨ y ∈ S := by
    simp only [S,mem_filter,mem_univ,true_and]
    by_contra! e
    have hp : P (H ⊔ edge x y) := ⟨sup_le sub ((edge_le_iff G).mpr (.inr a)),
      cap_add_edge a.ne cap (lt_of_le_of_ne (cap x) e.1) (lt_of_le_of_ne (cap y) e.2)⟩
    exact (H.lt_sup_edge x y a.ne b).ne ((hm.le_iff_eq hp).mp le_sup_left)
  have count : S.card * D ≤ arcs H := by
    calc _ = ∑ _ ∈ S, D := by simp
         _ = ∑ x ∈ S, deg H x := sum_congr rfl fun x hx => ((mem_filter.mp hx).2).symm
         _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have weight : ((∑ x ∈ S, deg G x : ℕ):ℝ) ≤ S.card * Δ := by
    push_cast
    calc _ ≤ ∑ _ ∈ S, Δ := sum_le_sum fun x _ => degree x
         _ = _ := by simp
  have loss : (arcs G:ℝ) ≤ arcs H + 2*((∑ x ∈ S, deg G x : ℕ):ℝ) := by exact_mod_cast loss_of_cover G H S cover
  have sc : (S.card:ℝ) * D ≤ arcs H := by exact_mod_cast count
  refine ⟨H,sub,cap,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left (show (arcs G:ℝ) - arcs H ≤ 2*(S.card*Δ) by linarith) (Nat.cast_nonneg (α := ℝ) D), mul_le_mul_of_nonneg_left sc hΔ]

end
end E713.Trim
