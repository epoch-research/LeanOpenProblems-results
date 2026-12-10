import Submission.CfsLocalAPI

/-!
# Passing from expanding graphs to arbitrary graphs

On a failed expansion test, split along the witnessing cut and combine the packs on its
sides. Only the smaller side is charged for the cut; its size at least doubles on passing
to the parent. This accounts for the ceiling-logarithmic term in the residual bound.
-/

namespace EGApprox
open Finset SimpleGraph Erdos184
universe u
variable {V : Type u}

private theorem costLE_lift [Fintype V] {s : Set V} [Fintype s] {P : SimpleGraph s} {p : ℕ}
    (h : CostLE P p) : CostLE P.spanningCoe p := by
  apply CostLE.of_induce (s := s)
  · rwa [induce_spanningCoe]
  · rw [support_spanningCoe]
    rintro x ⟨v, _, rfl⟩
    exact v.prop

private theorem lift_card [Fintype V] {s : Set V} [Fintype s] (P : SimpleGraph s)
    [Fintype P.spanningCoe.edgeSet] [Fintype P.edgeSet] :
    P.spanningCoe.edgeFinset.card = P.edgeFinset.card := by
  classical
  have h := card_edgeFinset_map (Function.Embedding.subtype (· ∈ s)) P
  simp only [edgeFinset_card, Fintype.card_eq_nat_card] at h ⊢
  exact h

private theorem lift_adj {s : Set V} {P : SimpleGraph s} {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    P.spanningCoe.Adj x y ↔ P.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
  map_adj_apply (f := Function.Embedding.subtype (· ∈ s)) (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

private theorem lift_residual_adj {s : Set V} (G : SimpleGraph V) (P : SimpleGraph s)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) (he : G.Adj x y) (hp : ¬P.spanningCoe.Adj x y) :
    (G.induce s \ P).spanningCoe.Adj x y :=
  (lift_adj hx hy).mpr ⟨he, fun h ↦ hp ((lift_adj hx hy).mpr h)⟩

open scoped Classical in
/-- Glue packs on complementary sides. Internal uncovered edges are counted on their own
sides; every other uncovered edge comes from an ordered pair in the cut. -/
private theorem merge_cut [Fintype V] (G : SimpleGraph V) {A B : Finset V}
    (hB : ∀ x, x ∈ B ↔ x ∉ A) {P : SimpleGraph A} {Q : SimpleGraph B} {p q : ℕ}
    (hleP : P ≤ G.induce A) (hleQ : Q ≤ G.induce B) (hp : CostLE P p) (hq : CostLE Q q) :
    ∃ R : SimpleGraph V, R ≤ G ∧ CostLE R (p + q) ∧
      (G \ R).edgeFinset.card ≤ ((G.induce A) \ P).edgeFinset.card +
        ((G.induce B) \ Q).edgeFinset.card + edgesBetween G A B := by
  let R := P.spanningCoe ⊔ Q.spanningCoe
  have hd : Disjoint P.spanningCoe Q.spanningCoe := by
    apply SimpleGraph.disjoint_left.mpr
    intro x y h₁ h₂
    exact ((hB x).mp (Subgraph.mem_of_adj_spanningCoe Q h₂)) (Subgraph.mem_of_adj_spanningCoe P h₁)
  refine ⟨R, sup_le ((map_le_iff_le_comap _ _ _).mpr hleP) ((map_le_iff_le_comap _ _ _).mpr hleQ),
    (costLE_lift hp).sup (costLE_lift hq) hd, ?_⟩
  let U := ((G.induce A) \ P).spanningCoe.edgeFinset
  let W := ((G.induce B) \ Q).spanningCoe.edgeFinset
  let T := (A ×ˢ B).filter (fun z ↦ G.Adj z.1 z.2)
  let X := T.image (fun z ↦ s(z.1, z.2))
  have hX : X.card ≤ edgesBetween G A B := card_image_le
  have cross {x y : V} (hx : x ∈ A) (hy : y ∈ B) (he : G.Adj x y) : s(x, y) ∈ X :=
    mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, he⟩, rfl⟩
  have cover : (G \ R).edgeFinset ⊆ U ∪ W ∪ X := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro h
      simp only [mem_edgeFinset, mem_edgeSet, R, sdiff_adj, sup_adj] at h
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact mem_union_left _ (mem_union_left _ (mem_edgeFinset.mpr
          (lift_residual_adj G P hx hy h.1 (fun he ↦ h.2 (.inl he)))))
      · exact mem_union_right _ (cross hx ((hB _).mpr hy) h.1)
      · exact mem_union_right _ (Sym2.eq_swap ▸ cross hy ((hB _).mpr hx) h.1.symm)
      · exact mem_union_left _ (mem_union_right _ (mem_edgeFinset.mpr
          (lift_residual_adj G Q ((hB _).mpr hx) ((hB _).mpr hy) h.1 (fun he ↦ h.2 (.inr he)))))
  have hU : U.card = ((G.induce A) \ P).edgeFinset.card := lift_card _
  have hW : W.card = ((G.induce B) \ Q).edgeFinset.card := lift_card _
  have bound := (card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le ..) hX))
  rw [hU, hW] at bound
  simpa only [edgeFinset_card, Fintype.card_eq_nat_card] using bound

/-- At a cut with two nonempty parts, the smaller one moves up at least one log level. -/
private theorem cut_potential {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    min a b + a * Nat.clog 2 a + b * Nat.clog 2 b ≤ (a + b) * Nat.clog 2 (a + b) := by
  have ordered (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
      x + x * Nat.clog 2 x + y * Nat.clog 2 y ≤ (x + y) * Nat.clog 2 (x + y) := by
    have hsmall : Nat.clog 2 x + 1 ≤ Nat.clog 2 (x + y) := by
      rw [Nat.clog_of_two_le (b := 2) (n := x + y) (by decide) (by omega)]
      exact Nat.add_le_add_right (Nat.clog_mono_right _ (by omega)) _
    have hlarge := Nat.clog_mono_right 2 (Nat.le_add_left y x)
    calc
      _ = x * (Nat.clog 2 x + 1) + y * Nat.clog 2 y := by ring
      _ ≤ x * Nat.clog 2 (x + y) + y * Nat.clog 2 (x + y) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hsmall) (Nat.mul_le_mul_left _ hlarge)
      _ = _ := (Nat.add_mul ..).symm
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab] using ordered a b ha hab
  · rw [min_eq_right hba]
    simpa only [Nat.add_comm b a, Nat.add_right_comm b] using ordered b a hb hba

private def cutBudget (p d n : ℕ) := p * n + d * (n * Nat.clog 2 n)

private theorem cutBudget_merge (p d : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cutBudget p d a + cutBudget p d b + d * min a b ≤ cutBudget p d (a + b) := by
  calc
    _ = p * (a + b) + d * (min a b + a * Nat.clog 2 a + b * Nat.clog 2 b) := by
      unfold cutBudget; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left d (cut_potential ha hb)) _

private theorem cutBudget_bound {k n : ℕ} (hk : 1000 ≤ k) (hn : n ≤ k ^ 100) :
    cutBudget (k ^ 76) (8 * k ^ 95) n ≤ 1000 * k ^ 99 * n := by
  have hk' : 0 < k := by omega
  have hlog : Nat.clog 2 n ≤ k ^ 2 := by
    have hpow : k ^ 100 ≤ 2 ^ (k * 100) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
    apply (Nat.clog_le_of_le_pow (hn.trans hpow)).trans
    rw [sq]
    exact Nat.mul_le_mul_left k (by omega)
  have hcost : 8 * k ^ 95 * Nat.clog 2 n ≤ 8 * k ^ 99 := calc
    _ ≤ 8 * k ^ 95 * k ^ 2 := Nat.mul_le_mul_left _ hlog
    _ = 8 * k ^ (95 + 2) := by rw [pow_add, mul_assoc]
    _ ≤ 8 * k ^ 99 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk' (by decide))
  calc
    _ = (k ^ 76 + 8 * k ^ 95 * Nat.clog 2 n) * n := by unfold cutBudget; ring
    _ ≤ (k ^ 99 + 8 * k ^ 99) * n := Nat.mul_le_mul_right n
      (Nat.add_le_add (Nat.pow_le_pow_right hk' (by decide)) hcost)
    _ ≤ _ := Nat.mul_le_mul_right n (by omega)

open scoped Classical in
private theorem cut_packing (hlocal : LocalNearAll.{u}) {k : ℕ} (hk : 1000 ≤ k)
    [Fintype V] (G : SimpleGraph V) (hn : Fintype.card V ≤ k ^ 100) :
    ∃ P : SimpleGraph V, P ≤ G ∧ CostLE P (Fintype.card V) ∧
      (G \ P).edgeFinset.card ≤ cutBudget (k ^ 76) (8 * k ^ 95) (Fintype.card V) := by
  induction hv : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst n
    by_cases he : Expands G univ (8 * k ^ 95)
    · obtain ⟨P, hP, hc, hrem⟩ := hlocal G k hk hn he
      exact ⟨P, hP, hc, hrem.trans (Nat.le_add_right ..)⟩
    · simp only [Expands, Classical.not_forall, not_le] at he
      obtain ⟨A, _, hcut⟩ := he
      let B := univ \ A
      change edgesBetween G A B < 8 * k ^ 95 * min A.card B.card at hcut
      have hpos := lt_min_iff.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hcut))
      have hsum : A.card + B.card = Fintype.card V := by
        rw [Nat.add_comm]; exact card_sdiff_add_card_eq_card (subset_univ _)
      have solve (S : Finset V) (hs : S.card < Fintype.card V) :=
        ih S.card hs (G.induce (S : Set V))
          ((Fintype.card_coe S).le.trans (hs.le.trans hn)) (Fintype.card_coe S)
      obtain ⟨P, hP, hcP, hrP⟩ := solve A (by omega)
      obtain ⟨Q, hQ, hcQ, hrQ⟩ := solve B (by omega)
      obtain ⟨R, hR, hcR, hrR⟩ := merge_cut G (A := A) (B := B) (by simp [B]) hP hQ hcP hcQ
      refine ⟨R, hR, hsum ▸ hcR, hrR.trans ?_⟩
      rw [← hsum]
      simp only [edgeFinset_card, Fintype.card_eq_nat_card] at hrP hrQ ⊢
      exact (Nat.add_le_add (Nat.add_le_add hrP hrQ) hcut.le).trans (cutBudget_merge _ _ hpos.1 hpos.2)

/-- One cost unit per ambient vertex suffices, with a uniform residual constant of `1000`. -/
theorem globalNearAll_one_1000 (hlocal : LocalNearAll.{u}) : GlobalNearAll.{u} 1 1000 := by
  classical
  intro V _ G k _ hn
  by_cases hk : 1000 ≤ k
  · obtain ⟨P, hP, hc, hr⟩ := cut_packing hlocal hk G hn
    exact ⟨P, hP, by simpa only [one_mul] using hc, hr.trans (cutBudget_bound hk hn)⟩
  · have crude (H : SimpleGraph V) [Fintype H.edgeSet] :
        H.edgeFinset.card ≤ 1000 * k ^ 99 * Fintype.card V := calc
      _ ≤ (Fintype.card V).choose 2 := H.card_edgeFinset_le_card_choose_two
      _ ≤ (Fintype.card V) ^ 2 := Nat.choose_le_pow ..
      _ ≤ k ^ 100 * Fintype.card V := by rw [sq]; exact Nat.mul_le_mul_right _ hn
      _ = k * k ^ 99 * Fintype.card V := by rw [show k ^ 100 = k * k ^ 99 from pow_succ' k 99]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    refine ⟨⊥, bot_le, CostLE.bot.mono (Nat.zero_le _), ?_⟩
    simpa only [edgeFinset_card, Fintype.card_eq_nat_card] using crude (G \ ⊥)

/-- The near-all estimate on expanding graphs implies the corresponding estimate on all graphs. -/
theorem globalNearAll_of_localNearAll (hlocal : LocalNearAll.{u}) :
    ∃ c e : ℕ, GlobalNearAll.{u} c e :=
  ⟨1, 1000, globalNearAll_one_1000 hlocal⟩

end EGApprox
