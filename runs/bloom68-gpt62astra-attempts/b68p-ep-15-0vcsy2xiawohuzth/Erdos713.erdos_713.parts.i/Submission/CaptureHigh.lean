import Submission.CaptureSampling
import Submission.CapturePlacement

/-! # Test 2a: diverging multiplicity on a positive density of pairs in any root set -/
namespace E713.Capture
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {Γ G : SimpleGraph V}

abbrev High (Γ : SimpleGraph V) (k : ℕ) (x y : V) := x ≠ y ∧ k ≤ cg Γ x y
lemma cg_swap (Γ : SimpleGraph V) (x y : V) : cg Γ x y = cg Γ y x := by simp only [cg,inter_comm]
private lemma high_sym {k : ℕ} {x y : V} (h : High Γ k x y) : High Γ k y x := ⟨h.1.symm,(cg_swap Γ x y) ▸ h.2⟩

omit [Fintype V] in
private lemma swap_inc (Γ : SimpleGraph V) (S B : Finset V) (R : V → V → Prop) :
    (∑ b ∈ B, (pairs R (nbrs Γ S b) (nbrs Γ S b)).card) =
    ∑ q ∈ pairs R S S, (B.filter (fun b => Γ.Adj b q.1 ∧ Γ.Adj b q.2)).card := by
  simp only [pairs,card_filter,nbrs,row,sum_product,sum_filter]
  rw [sum_comm]; apply sum_congr rfl; intro x _
  have dist (p : Prop) [Decidable p] (Z : Finset V) (g : V → ℕ) : (if p then ∑ z ∈ Z, g z else 0) = ∑ z ∈ Z, if p then g z else 0 := by split_ifs <;> simp_all
  simp_rw [dist]
  rw [sum_comm]; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro b _; split_ifs <;> tauto

private lemma high_fan [Nonempty V] (S T : Finset V) (hT : T.card ≤ 300)
    (many : 2000*S.card^2 + (Fintype.card V)*4000^2 < moment Γ S) :
    ∃ b : Fan → V, Injective b ∧ (∀ q, b q ∉ T) ∧ FanEdges Γ b ∧
      ∀ s, 4000 ≤ (nbrs Γ S (b (terminal s))).card := by
  classical
  let d (b : V) := (nbrs Γ S b).card
  let B := univ.filter (fun b => b ∉ T ∧ 4000 ≤ d b)
  let blocks (x y : V) := B.filter (fun b => Γ.Adj b x ∧ Γ.Adj b y)
  let low (x y : V) := (blocks x y).card ≤ 310
  let cost (b : V) := (pairs low (nbrs Γ S b) (nbrs Γ S b)).card
  have total : ∑ b ∈ B, cost b ≤ 310*S.card^2 := calc
    _ = _ := swap_inc Γ S B low
    _ ≤ ∑ _ ∈ pairs low S S, 310 := sum_le_sum fun q hq => by simp only [pairs,mem_filter] at hq; exact hq.2
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_comm 310]; gcongr; exact (card_le_card (show pairs low S S ⊆ S ×ˢ S by intro q h; simp only [pairs,mem_filter] at h; exact h.1)).trans_eq (by simp [sq])
  by_contra fail
  have per (b₀ : V) (hb : b₀ ∈ B) : d b₀^2 ≤ 2*cost b₀ := by
    obtain ⟨nb,db⟩ := (mem_filter.mp hb).2
    let D := nbrs Γ S b₀
    have counter : ∃ K : Finset V, K.card ≤ 10 ∧ ∀ c x y, c ∉ T ∪ K → x ∉ T ∪ K → y ∉ T ∪ K →
        4000 ≤ d c → x ≠ y → Γ.Adj b₀ x → Γ.Adj c x → Γ.Adj b₀ y → ¬Γ.Adj c y := by
      by_contra! h
      apply fail; apply fan_of_branches T b₀ nb (fun c => 4000 ≤ d c) db
      intro K hK; obtain ⟨c,x,y,hc,hx,hy,dd,ne,e1,e2,e3,e4⟩ := h K hK
      exact branch_of_square (big := fun c => 4000 ≤ d c) _ ⟨hc,hx,hy⟩ dd ne ⟨e1,e2,e3,e4⟩
    obtain ⟨K,hK,hit⟩ := counter
    let Z := T ∪ K
    have hZ : Z.card ≤ 310 := (card_union_le ..).trans (by omega)
    have cover : D ×ˢ D ⊆ pairs low D D ∪ (Z ×ˢ D) ∪ (D ×ˢ Z) ∪ D.diag := by
      rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      simp only [pairs,mem_union,mem_filter,mem_product,hx,hy,true_and,and_true,mem_diag]
      by_contra! hh
      have notlow : ¬ low x y := by tauto
      obtain ⟨c,hc,hcz⟩ := exists_mem_notMem_of_card_lt_card (hZ.trans_lt (lt_of_not_ge notlow))
      obtain ⟨hcB,e1,e2⟩ := mem_filter.mp hc
      exact hit c x y hcz (by tauto) (by tauto) (mem_filter.mp hcB).2.2 (by tauto)
        (mem_filter.mp hx).2 e1 (mem_filter.mp hy).2 e2
    have hle := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
    simp only [card_product,diag_card] at hle
    change D.card*D.card ≤ cost b₀ + Z.card*D.card + D.card*Z.card + D.card at hle
    change 4000 ≤ D.card at db; change D.card^2 ≤ _
    nlinarith [Nat.mul_le_mul_left D.card hZ,Nat.mul_le_mul_left D.card db]
  have all (b : V) : d b^2 ≤ (if b ∈ B then 2*cost b else 0) + (if b ∈ T then S.card^2 else 0) + 4000^2 := by
    by_cases hb : b ∈ B
    · simp only [if_pos hb]; have := per b hb; omega
    by_cases ht : b ∈ T
    · simp only [if_neg hb,if_pos ht]; have h : d b ≤ S.card := card_filter_le ..; nlinarith [Nat.pow_le_pow_left h 2]
    · have h : d b < 4000 := by by_contra! hn; exact hb (mem_filter.mpr ⟨mem_univ _,ht,hn⟩)
      simp only [if_neg hb,if_neg ht,zero_add]; nlinarith [Nat.pow_le_pow_left h.le 2]
  have hh := sum_le_sum (s := univ) fun b _ => all b
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  change (moment Γ S) ≤ _ at hh
  nlinarith [Nat.mul_le_mul_right (S.card^2) hT]

/-- Explicit finite thresholds for §2a: `d` is reciprocal root-pair density and `C` bounds `n/m²`.
Neither a maximum degree assumption nor a rate of divergence of the codegree is needed. -/
theorem highRootCentral {d C k : ℕ} (A : Finset V)
    (size : 100*(d+1) ≤ A.card) (order : Fintype.card V ≤ C*A.card^2)
    (density : A.card^2 ≤ d*(pairs (High Γ k) A A).card)
    (threshold : 1000 + 2*d*((8*d)^8)^2*(2000+C*4000^2) < k) : Nonempty (Central Γ) := by
  obtain ⟨U,hU,rich,dens⟩ := dense_rows (fun _ _ h => high_sym h) A density
  have hmass : k*(pairs (High Γ k) U U).card ≤ moment Γ U := by
    rw [wedge_id,card_pairs,mul_sum]; apply sum_le_sum; intro x _
    simp only [row,card_filter,mul_sum,mul_ite,mul_one,mul_zero]; apply sum_le_sum; intro y _; split_ifs with h
    · exact h.2
    · omega
  let w (x : V) := ∑ b ∈ N Γ x, (nbrs Γ U b).card
  have score : (∑ x ∈ U, w x) = moment Γ U := by simp only [w,weight_id,moment,sq]
  have ha : 0 < A.card := by omega
  have hpairs : 0 < (pairs (High Γ k) U U).card := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at dens; exact (Nat.not_lt_of_ge dens) (Nat.pow_pos ha)
  have hp : 0 < ∑ x ∈ U, w x := by rw [score]; exact lt_of_lt_of_le (Nat.mul_pos (by omega) hpairs) hmass
  obtain ⟨t,S,hS,_,_,rel,weight⟩ := sampleAnchors A U (High Γ k) w (8*d) id hp (by omega) (by
    intro F hF x hx
    have h := rich x hx
    have sub : row (High Γ k) A x \ F ⊆ row (High Γ k) (A \ id F) x := by intro y hy; simp only [row,mem_filter,mem_sdiff,id_eq] at hy ⊢; tauto
    have bd := (card_le_card_sdiff_add_card (s := row (High Γ k) A x) (t := F)).trans (Nat.add_le_add_right (card_le_card sub) _)
    nlinarith [Nat.mul_le_mul_left (4*d) bd,Nat.mul_le_mul_left (4*d) hF]) (fun _ => Subset.rfl) (fun _ _ => True) (by simp) (by simp)
  rw [score,show (∑ x ∈ S, w x) = _ from weight_id Γ S (fun b => (nbrs Γ U b).card)] at weight
  let c := (8*d)^8
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun b => (nbrs Γ S b).card) (fun b => (nbrs Γ U b).card)
  have mpos : 0 < moment Γ U := score ▸ hp
  have shrink : moment Γ U ≤ c^2 * moment Γ S := by
    have pw := Nat.pow_le_pow_left weight 2
    rw [mul_pow] at pw
    exact Nat.le_of_mul_le_mul_right (show moment Γ U * moment Γ U ≤ (c^2*moment Γ S)*moment Γ U by
      simpa [moment,pow_two,mul_assoc,c] using pw.trans (Nat.mul_le_mul_left _ cs)) mpos
  have large : 2000*S.card^2 + Fintype.card V * 4000^2 < moment Γ S := by
    have sa : S.card ≤ A.card := card_le_card (hS.trans hU)
    have need : k * A.card^2 ≤ 2*d*c^2 * moment Γ S := calc
      _ ≤ k*(2*d*(pairs (High Γ k) U U).card) := Nat.mul_le_mul_left _ dens
      _ = 2*d*(k*(pairs (High Γ k) U U).card) := by ring
      _ ≤ _ := by rw [mul_assoc (2*d)]; exact Nat.mul_le_mul_left _ (hmass.trans shrink)
    by_contra! h
    have up : moment Γ S ≤ (2000+C*4000^2)*A.card^2 := by nlinarith [Nat.pow_le_pow_left sa 2,Nat.mul_le_mul_right (4000^2) order]
    have contra := need.trans (Nat.mul_le_mul_left _ up)
    rw [← mul_assoc] at contra
    have := Nat.le_of_mul_le_mul_right contra (Nat.pow_pos ha)
    dsimp only [c] at this; omega
  let : Nonempty V := ⟨t 0⟩
  apply central_of_patches t
  intro p T hT
  obtain ⟨b,bi,bt,fan,big⟩ := high_fan S T hT large
  let F := T ∪ univ.image b
  have hF : F.card ≤ 310 := (card_union_le ..).trans (Nat.add_le_add hT (show (univ.image b).card ≤ 10 from card_image_le.trans (by simp [Fan])))
  obtain ⟨s,si,hs⟩ := freshLabels (I := Ln) F (fun l => nbrs Γ S (b (terminal (pslot p l)))) (by intro l; have := big (pslot p l); simp [Ln]; omega)
  let Z := F ∪ univ.image s
  have hZ : Z.card ≤ 318 := (card_union_le ..).trans (Nat.add_le_add hF (show (univ.image s).card ≤ 8 from card_image_le.trans (by simp [Ln])))
  obtain ⟨v,vi,hv⟩ := freshLabels (I := Ln × Fin 2) Z (fun q => common Γ (t q.1) (s q.1)) (by
    intro q; have h := (rel (s q.1) (mem_filter.mp (hs q.1).1).1 q.1).2
    rw [common_card,cg_swap]; simp [Ln]; omega)
  have ex (l) := notMem_union.mp (hs l).2
  have ez (j) := notMem_union.mp (hv j).2
  exact patch_of_parts b s v bi si vi (fun l q e => (ex l).2 (e ▸ mem_image_of_mem _ (mem_univ q)))
    (fun j q e => (notMem_union.mp (ez j).1).2 (e ▸ mem_image_of_mem _ (mem_univ q)))
    (fun j l e => (ez j).2 (e ▸ mem_image_of_mem _ (mem_univ l))) bt (fun l => (ex l).1)
    (fun j => (notMem_union.mp (ez j).1).1) fan (fun l => (mem_filter.mp (hs l).1).2) (fun l j => memCommon.mp (hv (l,j)).1)

/-- The high-root embedding test, with pins supplied in the ambient graph. -/
theorem highRoot {d C k : ℕ} (A : Finset V) (ready : PinReady Γ G)
    (size : 100*(d+1) ≤ A.card) (order : Fintype.card V ≤ C*A.card^2)
    (density : A.card^2 ≤ d*(pairs (High Γ k) A A).card)
    (threshold : 1000 + 2*d*((8*d)^8)^2*(2000+C*4000^2) < k) : Nonempty (H.Copy G) := by
  obtain ⟨c⟩ := highRootCentral A size order density threshold
  exact pinExtension ready c

end
end E713.Capture
