import Submission.ClanPacking
import Submission.RoundKernel

/-!# Quantitative graph quotient from a disjoint packing of neighborhoods.

The line representatives are the ball centers themselves. No probabilistic
sampling of representatives and no tail or maximum-degree constants appear in the
quotient edge estimate. -/

namespace Erdos713.Clan
open Finset Fintype
open scoped Classical symmDiff

section Sums
set_option linter.unusedSectionVars false
variable {I V : Type*} [Fintype I] [Fintype V]
noncomputable def entry (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0

theorem entry_bin (G : SimpleGraph V) (x y : V) : entry G x y = 0 ∨ entry G x y = 1 := by
  rw [entry]; split <;> simp

theorem entry_comm (G : SimpleGraph V) (x y : V) : entry G x y = entry G y x := by simp [entry,G.adj_comm]

theorem sum_entry (G : SimpleGraph V) (s t : Finset V) :
    (∑ x ∈ s, ∑ y ∈ t, entry G x y) = (G.interedges s t).card := by
  rw [SimpleGraph.interedges_def,Finset.card_filter,Nat.cast_sum,Finset.sum_product]
  unfold entry; simp

theorem sum_diff (G : SimpleGraph V) (x z : V) : (∑ y, |entry G x y - entry G z y|) = rowDiff G x z := by
  let s := G.neighborFinset x ∆ G.neighborFinset z
  have hh : s = univ.filter (fun y => y ∈ s) := by ext; simp
  change _ = ((s.card:ℕ):ℝ)
  conv_rhs => rw [hh,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl; intro y _
  simp [entry,s,Finset.mem_symmDiff]; split_ifs <;> simp_all

/-- Disjoint union of clan-vertex labels. -/
abbrev Slots (C : I → Finset V) := Σ i, C i

def node {C : I → Finset V} (x : Slots C) : V := x.2

def groupOf {C : I → Finset V} : Slots C → I := Sigma.fst

theorem sum_slot {M : Type*} [AddCommMonoid M] (C : I → Finset V) (f : V → M) :
    (∑ u : Slots C, f (node u)) = ∑ i, ∑ v ∈ C i, f v := by
  rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [node] using ((C i).sum_subtype (fun _ => Iff.rfl) f).symm

theorem sum_slot_union {M : Type*} [AddCommMonoid M] (C : I → Finset V)
    (hd : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint C) (f : V → M) :
    (∑ u : Slots C, f (node u)) = ∑ v ∈ Finset.univ.biUnion C, f v := by
  rw [sum_slot,Finset.sum_biUnion hd]

theorem sum_slot_group {M : Type*} [AddCommMonoid M] (C : I → Finset V) (i : I) (f : Slots C → M) :
    (∑ u ∈ fiber groupOf i, f u) = ∑ v : C i, f ⟨i,v⟩ := by
  classical
  rw [fiber,Finset.sum_filter,Fintype.sum_sigma]
  trans ∑ k, if k = i then ∑ v : C k, f ⟨k,v⟩ else 0
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i <;> simp [groupOf,hk]
  · simp

theorem card_fiber_slots (C : I → Finset V) (i : I) :
    (fiber (@groupOf I V C) i).card = (C i).card := by
  simpa using sum_slot_group C i (fun _ => (1 : ℕ))

theorem cellSum_entry (C : I → Finset V) (G : SimpleGraph V) (i j : I) :
    cellSum groupOf groupOf i j (fun x y : Slots C => entry G (node x) (node y)) = (G.interedges (C i) (C j)).card := by
  rw [cellSum,sum_slot_group]; simp_rw [sum_slot_group]
  simp only [node]; rw [←sum_entry,Finset.sum_subtype (C i) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact ((C j).sum_subtype (fun _ => Iff.rfl) _).symm

theorem cellSum_line (C : I → Finset V) (G : SimpleGraph V) (i j : I) (l : V) :
    cellSum groupOf groupOf i j (fun (x _ : Slots C) => entry G (node x) l) =
      ((C i).filter (fun x => G.Adj x l)).card * ((C j).card : ℝ) := by
  rw [cellSum,sum_slot_group]; simp_rw [sum_slot_group]
  simp only [node,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,←Finset.mul_sum]
  have hg : (∑ x : C i, entry G x.val l) = ∑ x ∈ C i, entry G x l := by
    exact ((C i).sum_subtype (fun _ => Iff.rfl) (fun x => entry G x l)).symm
  rw [hg,Finset.card_filter,Nat.cast_sum,mul_comm]
  simp [entry]

/-- The concrete output relation (both tests are on integer incidence counts). -/
def Quot (G : SimpleGraph V) (C : I → Finset V) (c : I → V) (i j : I) : Prop :=
  15 * (C i).card * (C j).card ≤ 16 * (G.interedges (C i) (C j)).card ∧
    15 * (C i).card ≤ 16 * ((C i).filter (fun x => G.Adj x (c j))).card

theorem good_iff_quot (G : SimpleGraph V) (C : I → Finset V) (c : I → V) (hc : ∀ i, c i ∈ C i) (i j : I) :
    GoodCell groupOf groupOf (fun x y : Slots C => entry G (node x) (node y))
      (fun k => ⟨k,⟨c k,hc k⟩⟩) i j ↔ Quot G C c i j := by
  have pos : (0:ℝ) < (C j).card := by exact_mod_cast Finset.card_pos.mpr ⟨c j,hc j⟩
  rw [GoodCell,Quot, volume,card_fiber_slots,card_fiber_slots,cellSum_entry,cellSum_line]
  simp only [node]
  constructor
  · rintro ⟨h₁,h₂⟩; constructor
    · exact_mod_cast (show (15:ℝ)*(C i).card*(C j).card ≤ 16*(G.interedges (C i) (C j)).card by linarith)
    · have h₃ : (15/16:ℝ)*(C i).card ≤ ((C i).filter (fun x => G.Adj x (c j))).card := by
        apply (mul_le_mul_iff_left₀ pos).mp
        rw [mul_assoc]; convert! h₂
      exact_mod_cast (show (15:ℝ)*(C i).card ≤ 16*((C i).filter (fun x => G.Adj x (c j))).card by linarith)
  · rintro ⟨h₁,h₂⟩
    have h₁' : (15:ℝ)*(C i).card*(C j).card ≤ 16*(G.interedges (C i) (C j)).card := by exact_mod_cast h₁
    have h₂' : (15:ℝ)*(C i).card ≤ 16*((C i).filter (fun x => G.Adj x (c j))).card := by exact_mod_cast h₂
    constructor
    · linarith
    · have hf : (15/16:ℝ)*(C i).card ≤ ((C i).filter (fun x => G.Adj x (c j))).card := by linarith
      rw [←mul_assoc]; convert! mul_le_mul_of_nonneg_right hf (le_of_lt pos)

/-- Coarse arc count on the balanced bipartite copies of the clan index type. -/
noncomputable def quotArcs (G : SimpleGraph V) (C : I → Finset V) (c : I → V) : ℕ :=
  (Rel.interedges (Quot G C c) Finset.univ Finset.univ).card

/-- In the union of the disjoint small-diameter clans, all but `80|U|r` arcs are
accounted for by a block which is both `15/16` full and `15/16` full at its designated
representative. This estimate holds for *every* choice of one representative per clan. -/
theorem dense_quot (G : SimpleGraph V) (C : I → Finset V) (c : I → V)
    (hc : ∀ i, c i ∈ C i) (hd : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint C)
    {r K : ℝ} (hK : 0 ≤ K) (hsize : ∀ i, ((C i).card : ℝ) ≤ K)
    (hr : ∀ i, ∀ x ∈ C i, ∀ z ∈ C i, (rowDiff G x z : ℝ) ≤ r) :
    let U := Finset.univ.biUnion C
    ((G.interedges U U).card : ℝ) ≤ quotArcs G C c * K^2 + 80 * (U.card*r) := by
  classical
  let U := Finset.univ.biUnion C
  let W (x y : Slots C) := entry G (node x) (node y)
  let ℓ i : Slots C := ⟨i,⟨c i,hc i⟩⟩
  have hRow (x x' : Slots C) (h : groupOf x = groupOf x') :
      (∑ y, |W x y - W x' y|) ≤ r := by
    have hz : node x' ∈ C (groupOf x) := by rw [h]; exact x'.2.property
    dsimp only [W]
    rw [sum_slot_union C hd (fun v => |entry G (node x) v - entry G (node x') v|)]
    apply (Finset.sum_le_univ_sum_of_nonneg (fun y => abs_nonneg (entry G (node x) y - entry G (node x') y))).trans
    rw [sum_diff]; exact hr _ _ x.2.property _ hz
  have hCol (x x' : Slots C) (h : groupOf x = groupOf x') : (∑ y, |W y x - W y x'|) ≤ r := by
    convert! hRow x x' h using 1
    apply Finset.sum_congr rfl; intro y _
    simp only [W,entry_comm G (node y) (node x),entry_comm G (node y) (node x')]
  have H := round_weight W (fun x y => entry_bin G _ _) groupOf groupOf (fun i => ⟨ℓ i,rfl⟩) ℓ
    (fun _ => rfl) hRow hCol
  have hm : (∑ x, ∑ y, W x y) = ((G.interedges U U).card : ℝ) := by
    unfold W; rw [← sum_entry]
    simp_rw [sum_slot_union C hd, U]
    exact sum_slot_union C hd (fun x => ∑ v ∈ univ.biUnion C, entry G x v)
  have hw : (∑ i, ∑ j, if GoodCell groupOf groupOf W ℓ i j then volume (@groupOf I V C) (@groupOf I V C) i j else 0) ≤
      (quotArcs G C c : ℝ) * K^2 := by
    have hh : ∀ i j, volume (@groupOf I V C) (@groupOf I V C) i j ≤ K^2 := by
      intro i j; rw [volume,card_fiber_slots,card_fiber_slots,sq]
      exact mul_le_mul (hsize i) (hsize j) (Nat.cast_nonneg _) hK
    calc
      _ ≤ ∑ i, ∑ j, (if Quot G C c i j then (1:ℝ) else 0)*K^2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [show GoodCell groupOf groupOf W ℓ i j ↔ Quot G C c i j from good_iff_quot G C c hc i j]
        split <;> simp [hh]
      _ = _ := by
        rw [quotArcs,Rel.interedges,Finset.card_filter,Nat.cast_sum,Finset.sum_product]
        simp_rw [← Finset.sum_mul]; simp
  have hs : Fintype.card (Slots C) = U.card := by simpa [U] using sum_slot_union C hd (fun _ => (1:ℕ))
  rw [hs,hm] at H
  dsimp only; dsimp only [U] at *
  linarith

end Sums
section Density
variable {V : Type*} [Fintype V]

/-- Arc budget for omitted vertices from the `L¹` degree irregularity. -/
theorem restrict_arcs_dev (G : SimpleGraph V) (U : Finset V) (d : ℝ) :
    (2 : ℝ) * G.edgeFinset.card ≤ (G.interedges U U).card +
      2 * (Uᶜ.card*d + ∑ x, |(G.degree x : ℝ)-d|) := by
  classical
  have h : G.interedges univ univ ⊆ G.interedges U U ∪ (G.interedges Uᶜ univ ∪ G.interedges univ Uᶜ) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨_,_,he⟩ := G.mem_interedges_iff.mp hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [G.mem_interedges_iff,hx,hy,he]
  have hcc := (card_le_card h).trans (Finset.card_union_le _ _)
  have hcc' := Finset.card_union_le (G.interedges Uᶜ univ) (G.interedges univ Uᶜ)
  rw [←count_arcs_comm G Uᶜ univ] at hcc'
  have he : 2 * G.edgeFinset.card ≤ (G.interedges U U).card + 2 * (G.interedges Uᶜ univ).card := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← count_arcs]; omega
  have hm : ((G.interedges Uᶜ univ).card : ℝ) ≤ Uᶜ.card*d + ∑ x, |(G.degree x : ℝ)-d| := by
    rw [count_arcs,Nat.cast_sum]
    calc
      _ ≤ ∑ x ∈ Uᶜ, (d+|(G.degree x : ℝ)-d|) := by
        refine Finset.sum_le_sum fun x _ => ?_; linarith [le_abs_self ((G.degree x : ℝ) - d)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        exact add_le_add_right (Finset.sum_le_univ_sum_of_nonneg (fun x => abs_nonneg ((G.degree x : ℝ)-d))) _
  exact (show (2:ℝ)*G.edgeFinset.card ≤ (G.interedges U U).card + 2*(G.interedges Uᶜ univ).card by exact_mod_cast he).trans (by linarith)

/-- Normalization under changing the number of vertices by the clan size. -/
private theorem rescale {ε n k d N q : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1/10)
    (hn : 0 ≤ n) (hk : 0 < k) (hd : 0 ≤ d) (hN : 0 ≤ N) (hq₀ : 0 ≤ q)
    (hsq : d^2 = k*n) (hsize : k*N ≤ (1+2*ε)*n)
    (hraw : (1-169*ε)*n*d ≤ q*((1+ε)*k)^2) :
    (1-200*ε) * N * Real.sqrt N ≤ q := by
  by_cases hpos : 0 ≤ 1-200*ε
  swap
  · exact le_trans (show _ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hN) (Real.sqrt_nonneg _)) hq₀
  have he : 0 ≤ 1+2*ε := by linarith
  have e1 : (1+ε)^2 ≤ 1+3*ε := by nlinarith [mul_nonneg he₀ (show 0 ≤ 1-ε by linarith)]
  have e2 : (1+2*ε)^2 ≤ 1+5*ε := by nlinarith [mul_nonneg he₀ (show 0 ≤ 1-4*ε by linarith)]
  have ec : ((1+ε)^2*(1+2*ε)^2) ≤ 1+10*ε := by
    apply (mul_le_mul e1 e2 (sq_nonneg _) (by linarith)).trans
    nlinarith [mul_nonneg he₀ (show 0 ≤ 2-15*ε by linarith)]
  have ew : (1-200*ε)*((1+ε)^2*(1+2*ε)^2) ≤ 1-169*ε := by
    apply (mul_le_mul_of_nonneg_left ec hpos).trans
    nlinarith [sq_nonneg ε]
  have hdN : k * Real.sqrt N ≤ (1+2*ε)*d := by
    apply (sq_le_sq₀ (mul_nonneg hk.le (Real.sqrt_nonneg N)) (mul_nonneg he hd)).mp
    calc
      _ = k*(k*N) := by rw [mul_pow,Real.sq_sqrt hN]; ring
      _ ≤ k*((1+2*ε)*n) := mul_le_mul_of_nonneg_left hsize hk.le
      _ = (1+2*ε)*d^2 := by rw [hsq];ring
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg d) (mul_nonneg he₀ he)]
  have hj : k^2*(N*Real.sqrt N) ≤ (1+2*ε)^2*(n*d) := by
    convert! mul_le_mul hsize hdN (mul_nonneg hk.le (Real.sqrt_nonneg _)) (mul_nonneg he hn) using 1 <;> ring
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (mul_pos (show 0 < 1+ε by linarith) hk))).mp
  calc
    (1-200*ε)*N*Real.sqrt N*((1+ε)*k)^2 = ((1-200*ε)*(1+ε)^2) * (k^2*(N*Real.sqrt N)) := by ring
    _ ≤ ((1-200*ε)*(1+ε)^2) * ((1+2*ε)^2*(n*d)) := mul_le_mul_of_nonneg_left hj (mul_nonneg hpos (sq_nonneg _))
    _ ≤ _ := hraw.trans' (by convert! mul_le_mul_of_nonneg_right ew (mul_nonneg hn hd) using 1 <;> ring)

/-- Main finite `smooth balls → dense quotient` implication. The prescribed number
of centers `N` is within `2ε` relative error of `n/k`; the edge count is at least
`(1-200ε)N√N`. The oriented two-sort relation is `Quot` on the subtype of centers;
the same representative is used on every incidence to that line-clan. -/
theorem quotient_of_balls (G : SimpleGraph V) (A : Finset V) {ε K r d : ℝ}
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1/10) (hK : 0 < K) (hd : 0 ≤ d) (hr : 0 ≤ r) (hR : r ≤ ε*d)
    (hsc : d^2 = K*(Fintype.card V)) (hvar : (∑ x, |(G.degree x : ℝ) - d|) ≤ ε*Fintype.card V*d)
    (hE : (1-ε)*Fintype.card V*d ≤ 2*G.edgeFinset.card)
    (hA : (1-ε)*Fintype.card V ≤ A.card)
    (hlo : ∀ a ∈ A, (1-ε)*K ≤ (ball G r a).card)
    (hhi : ∀ a ∈ A, ((ball G (2*r) a).card : ℝ) ≤ (1+ε)*K) :
    ∃ C : Finset V, C ⊆ A ∧ (C : Set V).PairwiseDisjoint (ball G r) ∧
      (∀ i ∈ C, (1-ε)*K ≤ (ball G r i).card ∧ ((ball G r i).card : ℝ) ≤ (1+ε)*K) ∧
      (1-2*ε)*Fintype.card V ≤ K*C.card ∧ K*C.card ≤ (1+2*ε)*Fintype.card V ∧
      (1-200*ε)*C.card*Real.sqrt C.card ≤ quotArcs G (fun c : C => ball G r c.val) Subtype.val := by
  classical
  obtain ⟨C,hCA,hdis,_,hC,hloC,hhiC,hcov⟩ := graph_pack G A he₀ (by linarith) hK.le hr hA hlo hhi
  let B (c : C) := ball G r c.val
  let U := univ.biUnion B
  have hU : U = C.biUnion (ball G r) := by ext; simp [U,B]
  have hc : ∀ c : C, c.val ∈ B c := fun c => by simp [B,hr]
  have hdis' : ((Finset.univ : Finset C) : Set C).PairwiseDisjoint B := by
    intro i _ j _ hne; exact hdis i.property j.property (fun e => hne (Subtype.ext e))
  have hvol : ∀ c : C, ((B c).card:ℝ) ≤ (1+ε)*K := fun c => (hC c c.property).2
  have hdiam : ∀ c : C, ∀ x ∈ B c, ∀ z ∈ B c, (rowDiff G x z : ℝ) ≤ 2*r :=
    fun _ _ hx _ hz => ball_diameter hx hz
  have hraw := dense_quot G B Subtype.val hc hdis' (mul_nonneg (by linarith) hK.le) hvol hdiam
  have hDel := restrict_arcs_dev G U d
  have hu : (Uᶜ.card : ℝ) ≤ 3*ε*Fintype.card V := by
    rw [hU,Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _)]; linarith
  have htot : (U.card:ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
  have hcharge : (U.card:ℝ)*(2*r) ≤ 2*(ε*Fintype.card V*d) := by
    convert! mul_le_mul htot (mul_le_mul_of_nonneg_left hR (le_of_lt zero_lt_two))
      (mul_nonneg (le_of_lt zero_lt_two) hr) (Nat.cast_nonneg _) using 1; ring
  have hs : (1-169*ε)*Fintype.card V*d ≤ (quotArcs G B Subtype.val : ℝ)*((1+ε)*K)^2 := by
    change ((G.interedges U U).card:ℝ) ≤ _ + 80*(U.card*(2*r)) at hraw
    linarith [mul_le_mul_of_nonneg_right hu hd]
  refine ⟨C,hCA,hdis,hC,hloC,hhiC,?_⟩
  exact rescale he₀ he₁ (Nat.cast_nonneg _) hK hd (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsc hhiC hs

end Density
end Erdos713.Clan
