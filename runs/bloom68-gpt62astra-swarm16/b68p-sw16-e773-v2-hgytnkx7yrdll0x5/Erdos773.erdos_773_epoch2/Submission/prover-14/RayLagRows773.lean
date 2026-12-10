import Submission.RayLagCount773

/-! # Selecting separated rows with many actual common sites

All the finite Cauchy and popularity estimates are on the original sets.
No probability independence, equal dyadic scales, or gcd hypothesis occurs here.
-/

namespace Erdos773.RayLag

open Finset

private theorem sum_indicator_card {α : Type*} [DecidableEq α] {X E : Finset α} (hE : E ⊆ X) :
    (∑ x ∈ X, if x ∈ E then 1 else 0) = E.card := by
  rw [← card_filter]; congr 1; ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hE h,h⟩⟩

/-- Cauchy in the *site* (e.g. `(a,n)`). The RHS counts the actual
intersection, including diagonal row pairs before any removal. -/
theorem shared_sites_cs {ι α : Type*} [DecidableEq α] (I : Finset ι) (X : Finset α)
    (B : ι → Finset α) (hB : ∀ i ∈ I, B i ⊆ X) :
    (∑ i ∈ I, (B i).card)^2 ≤ X.card *
      ∑ p ∈ I ×ˢ I, (B p.1 ∩ B p.2).card := by
  classical
  let F (x : α) := I.filter fun i => x ∈ B i
  have h₁ : (∑ x ∈ X, (F x).card) = ∑ i ∈ I, (B i).card := by
    simp_rw [F,card_filter]; rw [sum_comm]; exact sum_congr rfl (fun i hi => sum_indicator_card (hB i hi))
  have hcol (x : α) : (F x).card^2 = ((I ×ˢ I).filter (fun p => x ∈ B p.1 ∩ B p.2)).card := by
    rw [pow_two,← card_product]; congr 1; ext p
    simp only [F,mem_product,mem_filter,mem_inter]; tauto
  have h₂ : (∑ x ∈ X, (F x).card^2) = ∑ p ∈ I ×ˢ I, (B p.1 ∩ B p.2).card := by
    simp_rw [hcol,card_filter]; rw [sum_comm]
    exact sum_congr rfl fun p hp => sum_indicator_card (inter_subset_left.trans (hB p.1 (mem_product.mp hp).1))
  rw [← h₁,← h₂]; exact sq_sum_le_card_mul_sum_sq

/-- Finite popularity in cross-multiplied units. -/
theorem popular_card {α : Type*} (I : Finset α) (f : α → ℕ) {L K : ℕ} (hL : 0 < L)
    (hcap : ∀ i ∈ I, f i ≤ L) (hd : I.card*L ≤ K*∑ i ∈ I, f i) :
    I.card ≤ (2*K)*(I.filter (fun i => L ≤ 2*K*f i)).card := by
  let G := I.filter fun i => L ≤ 2*K*f i
  have hu : (2*K)*(∑ i ∈ I, f i) ≤ 2*K*G.card*L + I.card*L := calc
    _ = ∑ i ∈ I, (2*K)*f i := mul_sum ..
    _ ≤ ∑ i ∈ I, ((if L ≤ 2*K*f i then 2*K*L else 0)+L) := sum_le_sum (fun i hi => by
      split_ifs with h
      · exact (Nat.mul_le_mul_left (2*K) (hcap i hi)).trans (Nat.le_add_right ..)
      · omega)
    _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [G]; ring
  have hl : 2*(I.card*L) ≤ (2*K)*(∑ i ∈ I, f i) := (Nat.mul_le_mul_left 2 hd).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_right (by change I.card*L ≤ 2*K*G.card*L; omega) hL

/-- Rich ordered pairs: many common *identical* sites. -/
def sharedPairs {ι α : Type*} [DecidableEq α] (I : Finset ι) (X : Finset α)
    (B : ι → Finset α) (J : ℕ) : Finset (ι × ι) :=
  (I ×ˢ I).filter fun p => X.card ≤ J*(B p.1 ∩ B p.2).card

theorem sharedPairs_lower {ι α : Type*} [DecidableEq α] (I : Finset ι) (X : Finset α)
    (B : ι → Finset α) (hX : X.Nonempty) (hB : ∀ i ∈ I, B i ⊆ X) {K : ℕ}
    (hd : I.card*X.card ≤ K*∑ i ∈ I, (B i).card) :
    I.card^2 ≤ (2*K^2)*(sharedPairs I X B (2*K^2)).card := by
  have hc : I.card^2*X.card ≤ K^2*(∑ p ∈ I ×ˢ I, (B p.1 ∩ B p.2).card) := by
    apply Nat.le_of_mul_le_mul_left (c := X.card) _ (card_pos.mpr hX)
    calc
      _ = (I.card*X.card)^2 := by ring
      _ ≤ (K*∑ i ∈ I, (B i).card)^2 := Nat.pow_le_pow_left hd _
      _ = K^2*(∑ i ∈ I, (B i).card)^2 := mul_pow ..
      _ ≤ K^2*(X.card*(∑ p ∈ I ×ˢ I, (B p.1 ∩ B p.2).card)) := Nat.mul_le_mul_left _ (shared_sites_cs I X B hB)
      _ = _ := by ring
  have he : (I ×ˢ I).card = I.card^2 := by rw [card_product,pow_two]
  have hp := popular_card (I ×ˢ I) (fun p => (B p.1 ∩ B p.2).card) (K := K^2)
    (card_pos.mpr hX) (fun p h => card_le_card (inter_subset_left.trans (hB p.1 (mem_product.mp h).1)))
    (he.symm ▸ hc)
  exact he ▸ hp

/-- Almost-diagonal removal at *any* integer radius, using only row cardinality.
The orientation `m₁-m₂>b` is retained, not chosen anew at later sites. -/
theorem separate_pairs (I : Finset ℕ) (T : Finset (ℕ × ℕ)) (b : ℕ) (hT : T ⊆ I ×ˢ I)
    (hsym : ∀ p ∈ T, p.swap ∈ T) :
    T.card ≤ 2*(T.filter (fun p => b < p.1-p.2)).card + I.card*(2*b+1) := by
  let F := T.filter fun p => b < p.1-p.2
  let C := pairsOn I fun i => Icc (i-b) (i+b)
  have hC : C.card ≤ I.card*(2*b+1) := calc
    _ = ∑ i ∈ I, (Icc (i-b) (i+b)).card := card_pairsOn ..
    _ ≤ ∑ _i ∈ I, (2*b+1) := sum_le_sum fun i _ => by rw [Nat.card_Icc]; omega
    _ = _ := by simp
  have hs : T ⊆ (F ∪ F.image Prod.swap) ∪ C := by
    rintro ⟨m,n⟩ h
    by_cases h₁ : b < m-n
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,h₁⟩))
    by_cases h₂ : b < n-m
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(n,m),mem_filter.mpr ⟨hsym _ h,h₂⟩,rfl⟩))
    exact mem_union_right _ (mem_pairsOn.mpr ⟨(mem_product.mp (hT h)).1,mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩⟩)
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ (F.card + (F.image Prod.swap).card) + C.card := (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    _ ≤ _ := (Nat.add_le_add (Nat.add_le_add_left card_image_le _) hC).trans_eq (by change F.card+F.card+_ = 2*F.card+_; rw [two_mul F.card])

/-- With `I ⊆ [U,2U]` the oriented, separated pairs still have density `1/(4J)`.
The cutoff is `⌊U/(16J)⌋`; no independent estimates for the two site coordinates. -/
theorem separated_lower {U J : ℕ} (I : Finset ℕ) (T : Finset (ℕ × ℕ)) (hU : 8*J ≤ U)
    (hI : I.card ≤ 2*U) (hT : T ⊆ I ×ˢ I) (hsym : ∀ p ∈ T, p.swap ∈ T)
    (hd : U^2 ≤ J*T.card) :
    U^2 ≤ 4*J*(T.filter (fun p => U/(16*J) < p.1-p.2)).card := by
  let b := U/(16*J)
  let F := T.filter fun p => b < p.1-p.2
  have hb : b*(16*J) ≤ U := Nat.div_mul_le_self ..
  have hb' : (2*J)*2*(2*b+1) ≤ U := by nlinarith only [hb,hU]
  have hnear : 2*(J*(I.card*(2*b+1))) ≤ U^2 := calc
    _ ≤ 2*(J*((2*U)*(2*b+1))) := by gcongr
    _ = U*((2*J)*2*(2*b+1)) := by ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ hb'
  have hc : U^2 ≤ J*(2*F.card) + J*(I.card*(2*b+1)) :=
    (hd.trans (Nat.mul_le_mul_left _ (separate_pairs I T b hT hsym))).trans_eq (Nat.mul_add ..)
  change U^2 ≤ 4*J*F.card
  nlinarith only [hc,hnear]

/-- Split a common-site set into many actual base fibers, without sampling the
coordinates separately. -/
theorem shared_base_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (N : Finset β) (B : Finset (α × β)) {J : ℕ} (hN : N.Nonempty)
    (hB : B ⊆ A ×ˢ N) (hd : A.card*N.card ≤ J*B.card) :
    ∃ (G : Finset α) (S : α → Finset β), G ⊆ A ∧ A.card ≤ 2*J*G.card ∧ ∀ a ∈ G,
      S a ⊆ N ∧ N.card ≤ 2*J*(S a).card ∧ ∀ n ∈ S a, (a,n) ∈ B := by
  let S (a : α) := N.filter fun n => (a,n) ∈ B
  have he : pairsOn A S = B := by
    ext p; rw [mem_pairsOn]; constructor
    · exact fun h => (mem_filter.mp h.2).2
    · intro h; have hp := mem_product.mp (hB h); exact ⟨hp.1,mem_filter.mpr ⟨hp.2,h⟩⟩
  let G := A.filter fun a => N.card ≤ 2*J*(S a).card
  rw [← he,card_pairsOn] at hd
  exact ⟨G,S,filter_subset ..,popular_card A (fun a => (S a).card) (card_pos.mpr hN)
    (fun _ _ => card_le_card (filter_subset ..)) hd,fun _ ha => ⟨filter_subset ..,(mem_filter.mp ha).2,
      fun _ hn => (mem_filter.mp hn).2⟩⟩

end Erdos773.RayLag
