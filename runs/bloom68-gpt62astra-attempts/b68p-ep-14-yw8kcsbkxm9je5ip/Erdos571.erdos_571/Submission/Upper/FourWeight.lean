import Submission.Upper.FourPeel
import Submission.Upper.FourRays

/-! Weight accounting on all deleted incidences. Use ordered pairs of ray
names: the overlap of two square lists in one independent class has size at
most `g²`. Charging pairwise overlaps is an elementary alternative to
weighted Cauchy--Schwarz; the weaker constant still multiplies `D³`. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch

variable {I X V : Type}

open Classical in
private lemma union_fee (K : I → Finset X) (S : Finset I) {m : ℕ}
    (bound : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (K i ∩ K j).card ≤ m) :
    ∑ i ∈ S, (K i).card ≤ (S.biUnion K).card + S.card^2*m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have old := ih (fun p hp q hq ↦ bound p (mem_insert_of_mem hp) q (mem_insert_of_mem hq))
    have cap : (K i ∩ S.biUnion K).card ≤ S.card*m := by
      apply le_trans _ (card_biUnion_le_card_mul S (fun j ↦ K i ∩ K j) m (fun j hj ↦
        bound i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun eq ↦ hi (eq ▸ hj))))
      apply card_le_card; intro z hz; obtain ⟨a,b⟩ := mem_inter.mp hz; obtain ⟨j,hj,hz⟩ := mem_biUnion.mp b
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨a,hz⟩⟩
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi]
    have eq := card_union_add_card_inter (K i) (S.biUnion K)
    have grow : S.card^2*m + S.card*m ≤ (S.card+1)^2*m := by nlinarith only [Nat.zero_le m,Nat.zero_le (S.card*m)]
    omega

open Classical in
/-- One independent class on one sink: at most `D` lists on `D` names. -/
theorem independent_weight (R : I → Finset V) (S : Finset I) (N : Finset V) {D g : ℕ}
    (rows : S.card ≤ D) (names : N.card ≤ D) (inside : ∀ i ∈ S, R i ⊆ N)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (R i ∩ R j).card ≤ g) :
    ∑ i ∈ S, (R i).card^2 ≤ (g^2+1)*D^2 := by
  classical
  let _ : DecidableEq (V × V) := Classical.decEq _
  let K (i : I) := R i ×ˢ R i
  have cap := union_fee K S (m := g^2) (fun i hi j hj ne ↦ by
    calc _ = ((R i ∩ R j) ×ˢ (R i ∩ R j)).card := congrArg card (by ext p; simp [K,and_assoc,and_left_comm])
         _ ≤ _ := by rw [card_product,← pow_two]; exact Nat.pow_le_pow_left (apart i hi j hj ne) 2)
  have inc : S.biUnion K ⊆ N ×ˢ N := by
    intro p hp; obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact mem_product.mpr ⟨inside i hi (mem_product.mp hp).1,inside i hi (mem_product.mp hp).2⟩
  have sz : (S.biUnion K).card ≤ D^2 := (card_le_card inc).trans (by rw [card_product,← pow_two]; exact Nat.pow_le_pow_left names 2)
  simp only [K,card_product,← pow_two] at cap
  calc _ ≤ (S.biUnion K).card + S.card^2*g^2 := cap
       _ ≤ D^2 + D^2*g^2 := Nat.add_le_add sz (Nat.mul_le_mul_right (g^2) (Nat.pow_le_pow_left rows 2))
       _ = _ := by ring

/-- Sufficient square weight for the two deletion rules. -/
def budget (g : ℕ) := g + g*(g^2+1)

/-- Source deletions cost `g D³`; each of the `g` sink color classes costs
`(g²+1) D³`. Thus deletion cannot exhaust the incidence system. -/
theorem firm_of_mass [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D g Q : ℕ}
    (Z : Rays G D g Q) (deg : ∀ v, G.degree v ≤ D) (mass : budget g * D^3 < squareMass Z.centers Z.rays) :
    ∃ T ⊆ Z.centers ×ˢ Z.centers, T.Nonempty ∧ Firm Z.rays g T := by
  classical
  let W := Z.centers; let R := Z.rays; let T := W ×ˢ W
  let wt (e : V × V) := (R e.1 e.2).card^2
  rcases peel_or_color R g T with ans | ⟨col,low,ind⟩
  · exact ans
  exfalso; apply mass.not_ge
  change (∑ w ∈ W, ∑ u ∈ W, (R w u).card^2) ≤ _
  have total : ∑ e ∈ T, wt e = ∑ w ∈ W, ∑ u ∈ W, (R w u).card^2 := sum_product ..
  let F (c : Option (Fin g)) := T.filter fun e ↦ col e = c
  have memF {c : Option (Fin g)} {e : V × V} (he : e ∈ F c) : e.1 ∈ W ∧ e.2 ∈ W ∧ col e = c :=
    ⟨(mem_product.mp (mem_filter.mp he).1).1,(mem_product.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩
  have src : ∑ e ∈ F none, wt e ≤ g*D^3 := by
    have size := card_le_mul_card_image_of_maps_to (s := F none) (t := W) (f := Prod.snd) (fun _ he ↦ (memF he).2.1) g
      (fun u _ ↦ (card_le_card (fun e he ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,
        (mem_filter.mp he).2,(memF (mem_filter.mp he).1).2.2⟩)).trans (low u))
    have bd := sum_le_sum (s := F none) (fun e _ ↦ Nat.pow_le_pow_left ((card_le_card (Z.ray_adj e.1 e.2)).trans (deg _)) 2)
    change ∑ e ∈ F none, wt e ≤ ∑ _ ∈ F none, D^2 at bd
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bd
    exact bd.trans ((Nat.mul_le_mul_right _ (size.trans (Nat.mul_le_mul_left _ Z.size))).trans_eq (by ring))
  have sink (i : Fin g) : ∑ e ∈ F (some i), wt e ≤ (g^2+1)*D^3 := by
    let H := F (some i)
    have mapW (e : V × V) (he : e ∈ H) := (memF he).1
    rw [← sum_fiberwise_of_maps_to mapW wt]
    have per (w : V) (_ : w ∈ W) : ∑ e ∈ H with e.1 = w, wt e ≤ (g^2+1)*D^2 := by
      let K := H.filter fun e ↦ e.1 = w
      have sz : K.card ≤ W.card := card_le_card_of_injOn Prod.snd (fun _ he ↦ (memF (mem_filter.mp he).1).2.1)
        (fun e he f hf eq ↦ Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq)
      apply independent_weight (fun e : V × V ↦ R e.1 e.2) K (G.neighborFinset w) (sz.trans Z.size) (deg w)
      · intro e he; exact (mem_filter.mp he).2 ▸ Z.ray_adj e.1 e.2
      · intro e he f hf ne
        have se := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
        apply le_of_lt; apply lt_of_not_ge
        intro big
        exact ind e (mem_filter.mp (mem_filter.mp he).1).1 f (mem_filter.mp (mem_filter.mp hf).1).1
          ⟨se,fun eq ↦ ne (Prod.ext se eq),big⟩ i (memF (mem_filter.mp he).1).2.2 (memF (mem_filter.mp hf).1).2.2
    have z := sum_le_sum per
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at z
    exact z.trans ((Nat.mul_le_mul_right _ Z.size).trans_eq (by ring))
  rw [← total,← sum_fiberwise T col wt,Fintype.sum_option]
  apply le_trans (Nat.add_le_add src (sum_le_sum (s := univ) fun i _ ↦ sink i))
  simp [budget,Nat.add_mul,Nat.mul_assoc]

end Erdos571.Local.Four
