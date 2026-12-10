import Submission.EG184.Targets184
import Submission.EG184.Boost184

/-! # From core compression to an active dyadic saving

Only the edges from the inner core to the next core's extra vertices are
prepacked.  The covered graph is extended by isolated vertices before being
subtracted from the ambient graph. Splitting off exactly that graph pays
for the prepacking without assuming that deleting edges decreases `cost`.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work
namespace Active184

/-- Forgetting the orientation is injective on the cut oriented out of `H`. -/
private theorem cut_card_le_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) :
    (G.interedges H Hᶜ).card ≤ G.edgeFinset.card := by
  apply Finset.card_le_card_of_injOn (fun p : V × V ↦ s(p.1, p.2))
  · intro p hp
    exact mem_edgeFinset.mpr (G.mem_interedges_iff.mp hp).2.2
  · intro p hp q hq he
    rcases Sym2.eq_iff.mp he with h | ⟨hx, _⟩
    · exact Prod.ext h.1 h.2
    · exact False.elim ((Finset.mem_compl.mp (G.mem_interedges_iff.mp hq).2.1)
        (hx ▸ (G.mem_interedges_iff.mp hp).1))

/-- Prepacking on the vertex type `H₂` pays only for its order. Both induced
sides of the original cut survive unchanged. The count `m` bounds the near
part of the remaining cut; the far part is charged in the original graph. -/
private theorem prepack : ∃ C : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
    (H H₂ : Finset V), H ⊆ H₂ → ∃ (G' : SimpleGraph V) (m : ℕ),
      G'.induce (H : Set V) = G.induce (H : Set V) ∧
      G'.induce (Hᶜ : Set V) = G.induce (Hᶜ : Set V) ∧
      (G'.interedges H Hᶜ).card ≤ (G.interedges H₂ᶜ H).card + m ∧
      (m : ℝ) ≤ C * (H₂.card : ℝ) ^ (129/100 : ℝ) ∧
      cost G ≤ C * H₂.card + cost G' := by
  classical
  obtain ⟨C, pack⟩ := boost_129.{0}
  refine ⟨C, fun {V} _ G H H₂ hn ↦ ?_⟩
  let F := G.between (H : Set V) (H : Set V)ᶜ
  -- On `H₂`, these are precisely the edges between `H` and `H₂ \ H`.
  let J := F.induce (H₂ : Set V)
  let f : (H₂ : Set V) ↪ V := Function.Embedding.subtype _
  obtain ⟨R, _, he, hc⟩ := pack J
  let D := (J \ R).map f
  let G' := G \ D
  have hDF : D ≤ F := (map_monotone f sdiff_le).trans (F.spanningCoe_induce_le _)
  have hDG : D ≤ G := hDF.trans between_le
  have same {x y : V} (hxy : x ∈ H ↔ y ∈ H) : G'.Adj x y ↔ G.Adj x y := by
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hD ↦ ?_⟩⟩
    have sep := (hDF hD).2
    change (x ∈ H ∧ y ∉ H ∨ x ∉ H ∧ y ∈ H) at sep
    tauto
  refine ⟨G', R.edgeFinset.card, ?_, ?_, ?_, ?_, ?_⟩
  · ext x y; exact same (iff_of_true x.prop y.prop)
  · ext x y; exact same (iff_of_false x.prop y.prop)
  · have sub : G'.interedges H Hᶜ ⊆ G.interedges H H₂ᶜ ∪ (R.map f).interedges H Hᶜ := by
      rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,hadj⟩ := G'.mk_mem_interedges_iff.mp h
      by_cases hy₂ : y ∈ H₂
      · let u : (H₂ : Set V) := ⟨x, hn hx⟩
        let v : (H₂ : Set V) := ⟨y, hy₂⟩
        have huv : J.Adj u v := ⟨hadj.1, Or.inl ⟨hx, Finset.mem_compl.mp hy⟩⟩
        have hr : R.Adj u v := by
          by_contra hnot
          exact hadj.2 ((map_adj f (J \ R) x y).mpr ⟨u, v, ⟨huv, hnot⟩, rfl, rfl⟩)
        exact Finset.mem_union_right _ ((R.map f).mk_mem_interedges_iff.mpr
          ⟨hx, hy, (map_adj f R x y).mpr ⟨u, v, hr, rfl, rfl⟩⟩)
      · exact Finset.mem_union_left _ (G.mk_mem_interedges_iff.mpr
          ⟨hx, Finset.mem_compl.mpr hy₂, hadj.1⟩)
    let _ : Std.Symm G.Adj := G.symm
    have far : (G.interedges H H₂ᶜ).card = (G.interedges H₂ᶜ H).card :=
      Rel.card_interedges_comm (r := G.Adj) _ _
    have near := cut_card_le_edges (R.map f) H
    have hmap : (R.map f).edgeFinset.card = R.edgeFinset.card := by
      simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using card_edgeFinset_map f R
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add far.le (near.trans_eq hmap)))
  · simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using he
  · have split : cost G ≤ cost G' + cost D := by
      simpa only [sdiff_bot] using Boost184.cost_sdiff_trans (R := ⊥) bot_le hDG
    have cheap : cost D ≤ C * H₂.card := by
      rw [show cost D = cost (J \ R) from cost_map ..]
      simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using hc
    omega

set_option exponentiation.threshold 1000 in
/-- Each contribution to the remaining cut uses at most half the budget.
For the near contribution it suffices that `2*C*X^8 ≤ X^9 ≤ √s`. -/
private theorem crossing_budget {s n m u X C : ℕ} (hX : 2 ≤ X) (hC : 2*C ≤ X)
    (hs : X^1000 ≤ s) (hn : n ≤ s) (hm : (m : ℝ) ≤ C * (n : ℝ)^(129/100 : ℝ))
    (hu : X^12 * u ≤ s^2) : X^8 * (u + m) ≤ s^2 := by
  have hx : 0 < X := by omega
  have hfar : 2*(X^8*u) ≤ s^2 := calc
    _ = (2 * X^8)*u := by ring
    _ ≤ (X^4 * X^8)*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (hX.trans (Nat.le_self_pow (by decide : 4 ≠ 0) X)))
    _ = X^12*u := by ring
    _ ≤ _ := hu
  have h18 : X^18 ≤ s := (Nat.pow_le_pow_right hx (by decide : 18 ≤ 1000)).trans hs
  have hsNat : 1 ≤ s := (pow_pos hx 18).trans_le h18
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hsNat
  have coeff : 2 * (C : ℝ) * (X : ℝ)^8 ≤ (s : ℝ)^(1/2 : ℝ) := calc
    _ ≤ (X : ℝ) * (X : ℝ)^8 := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)
    _ = Real.sqrt ((X : ℝ)^18) := by
      rw [show (X : ℝ)^18 = ((X : ℝ)^9)^2 by ring, Real.sqrt_sq (by positivity)]; ring
    _ ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast h18)
    _ = _ := Real.sqrt_eq_rpow _
  have nearR : 2 * ((X : ℝ)^8 * m) ≤ (s : ℝ)^2 := calc
    _ ≤ 2 * ((X : ℝ)^8 * (C * (n : ℝ)^(129/100 : ℝ))) := by gcongr
    _ = (2 * (C : ℝ) * (X : ℝ)^8) * (n : ℝ)^(129/100 : ℝ) := by ring
    _ ≤ (s : ℝ)^(1/2 : ℝ) * (s : ℝ)^(129/100 : ℝ) :=
      mul_le_mul coeff (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num))
        (by positivity) (by positivity)
    _ = (s : ℝ)^(1/2 + 129/100 : ℝ) := (Real.rpow_add (zero_lt_one.trans_le hs1) ..).symm
    _ ≤ (s : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
    _ = _ := Real.rpow_two _
  have hnear : 2 * (X^8*m) ≤ s^2 := by exact_mod_cast nearR
  rw [Nat.mul_add]; omega

/-- The compressor's extra labels are small on both denominators. -/
private theorem interface_caps {a A X s h d : ℕ} (hx : 0 < X) (hA : 2*A ≤ X)
    (ha : a*X^2 ≤ A*s) (hh : s ≤ X*h) (hd : 4*s ≤ d*X) :
    2*a ≤ h ∧ 4*a ≤ d := by
  have hscale : 2*a*X ≤ s := by
    apply Nat.le_of_mul_le_mul_left (c := X) _ hx
    calc X*(2*a*X) = 2*(a*X^2) := by ring
         _ ≤ 2*(A*s) := Nat.mul_le_mul_left _ ha
         _ = (2*A)*s := by ring
         _ ≤ X*s := Nat.mul_le_mul_right _ hA
  refine ⟨Nat.le_of_mul_le_mul_right (hscale.trans (hh.trans_eq (Nat.mul_comm ..))) hx, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ hx
  calc (4*a)*X = 2*(2*a*X) := by ring
       _ ≤ 2*s := Nat.mul_le_mul_left _ hscale
       _ ≤ 4*s := Nat.mul_le_mul_right _ (by decide)
       _ ≤ _ := hd

/-- Count quotient edges against the *new* order, even when the exterior is empty. -/
private theorem quotient_cap {m e b a d : ℕ} (hQ : m ≤ e + a*(b+a))
    (he : 4*e ≤ d*b) (ha : 4*a ≤ d) : 2*m ≤ d*(b+a) := by
  have h₁ := he.trans (Nat.mul_le_mul_left d (Nat.le_add_right b a))
  have h₂ : 4*(a*(b+a)) ≤ d*(b+a) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (b+a) ha
  omega

end Active184

/-- A uniform core compressor gives the order saving, density cap, and linear
charge required for every sufficiently large active dyadic piece. -/
theorem active184 : CoreCompressor → ActiveSaving := by
  classical
  rintro ⟨A, X₀, compress⟩
  obtain ⟨C, pack⟩ := Active184.prepack
  let cutoff := X₀ + 2*A + 2*C + 2
  refine ⟨C * 12^6 + A, max (32^40) cutoff, fun {V} _ G j hj hs hm ↦ ?_⟩
  obtain ⟨X, H, H₂, hx, hcut, _, hcap, hbase, gap⟩ := dyadic_nested_core_gap_of_le
    ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj) G hs hm
  change X₀ + 2*A + 2*C + 2 ≤ X at hcut
  obtain ⟨G', m, hcore, hext, hcount, hmnear, hcost⟩ := pack G H H₂ gap.nested
  have deg (v : V) (hv : v ∈ H) : Fintype.card V ≤ X * (G'.neighborFinset v ∩ H).card := by
    let w : (H : Set V) := ⟨v, hv⟩
    change Fintype.card V ≤ X * coreDegreeInto G' H w
    rw [coreDegreeInto_eq_induce_degree]
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hcore]
      using gap.internal_degree w
  have cross := (Nat.mul_le_mul_left (X^8) hcount).trans
    (Active184.crossing_budget (by omega) (by omega) hcap H₂.card_le_univ hmnear gap.crossing_le)
  have hH : H.Nonempty := Finset.card_pos.mp gap.card_pos
  obtain ⟨a, Q, ha, hQ, hbill⟩ := compress G' H X hH (by omega) hx hcap deg cross
  have hsize : Fintype.card V ≤ X*H.card := by
    obtain ⟨v, hv⟩ := hH
    exact (deg v hv).trans (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_right))
  obtain ⟨h2a, h4a⟩ := Active184.interface_caps hx (by omega) ha hsize hbase
  refine ⟨H.card, Hᶜ.card + a, Q, ?_, ?_, ?_⟩
  · have := Finset.card_add_card_compl H
    omega
  · apply Active184.quotient_cap hQ _ h4a
    have ce := congrArg (fun S : Set V ↦ (G.induce S).edgeSet.ncard) (Finset.coe_compl H)
    simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard, hext, ce]
      using gap.induced_quarter
  · calc cost G ≤ C * H₂.card + cost G' := hcost
         _ ≤ C * (12^6 * H.card) + (A*H.card + cost Q) :=
           Nat.add_le_add (Nat.mul_le_mul_left _ gap.card_ratio) hbill
         _ = _ := by ring

end EG184Work
