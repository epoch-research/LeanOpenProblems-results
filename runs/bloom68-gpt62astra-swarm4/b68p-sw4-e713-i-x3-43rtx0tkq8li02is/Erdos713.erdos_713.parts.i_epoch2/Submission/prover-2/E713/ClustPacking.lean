import Submission.E713.ClustBalls

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology

noncomputable section
namespace E713.Port.Clustering

structure Family (V : Type*) where
  sets : Finset (Finset V)
  four : ∀ S ∈ sets, S.card = 4
  disj : (sets : Set (Finset V)).PairwiseDisjoint id

instance {V : Type*} : Inhabited (Family V) :=
  ⟨⟨∅,by simp,by simp⟩⟩

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : Panels G}

def Family.out (p : Family V) : Finset V := univ \ p.sets.biUnion id

def Family.cost (p : Family V) (G : SimpleGraph V) : ℕ :=
  ∑ S ∈ p.sets, ∑ a ∈ S, ∑ b ∈ S, distN G a b

/-- Rigidity of nested finite balls turns an image of a set of centers into a packing. -/
theorem pack_balls {T Z : Finset V} {R : ℝ} (hR : 0 ≤ R) (hZT : Z ⊆ T)
    (hi : ∀ a ∈ Z, 4 ≤ (ball G T R a).card)
    (ho : ∀ a ∈ Z, (ball G T (3*R) a).card ≤ 4) :
    ∃ p : Family V, Z ⊆ p.sets.biUnion id ∧ (p.cost G : ℝ) ≤ 32*R*(Fintype.card V) := by
  let B := ball G T R
  let O := ball G T (3*R)
  let K := Z.image B
  have hsub (a : V) : B a ⊆ O a := ball_mono T (by linarith) a
  have hfour (a : V) (ha : a ∈ Z) : (B a).card = 4 :=
    le_antisymm ((card_le_card (hsub a)).trans (ho a ha)) (hi a ha)
  have heq (a : V) (ha : a ∈ Z) : B a = O a :=
    eq_of_subset_of_card_le (hsub a) ((ho a ha).trans (hi a ha))
  have hK : ∀ S ∈ K, S.card = 4 := by
    intro S hS; obtain ⟨a,ha,rfl⟩ := mem_image.mp hS; exact hfour a ha
  have hd : (K : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS U hU hne
    change Disjoint S U
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hU
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hinc : B c ⊆ O a := overlap hx hx'
    rw [← heq a ha] at hinc
    exact hne (eq_of_subset_of_card_le hinc (by rw [hfour a ha,hfour c hc])).symm
  let p : Family V := ⟨K,hK,hd⟩
  refine ⟨p,?_,?_⟩
  · intro a ha
    exact mem_biUnion.mpr ⟨B a, mem_image_of_mem B ha, self_in_ball (hZT ha) hR⟩
  · have hdiam (S : Finset V) (hS : S ∈ K) (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) :
        (distN G a b : ℝ) ≤ 2*R := by
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hS
      have h1 := (mem_ball.mp ha).2
      have h2 := (mem_ball.mp hb).2
      rw [dist_comm G c a] at h1
      have he : (distN G a b : ℝ) ≤ (distN G a c : ℝ) + distN G c b := by exact_mod_cast dist_triangle G a c b
      linarith
    change ((∑ S ∈ K, ∑ a ∈ S, ∑ b ∈ S, distN G a b : ℕ) : ℝ) ≤ _
    simp only [Nat.cast_sum]
    calc ∑ S ∈ K, ∑ a ∈ S, ∑ b ∈ S, (distN G a b : ℝ) ≤ ∑ _S ∈ K, 32*R := by
          apply sum_le_sum; intro S hS
          calc ∑ a ∈ S, ∑ b ∈ S, (distN G a b : ℝ) ≤ ∑ _a ∈ S, ∑ _b ∈ S, 2*R :=
                sum_le_sum (fun a ha => sum_le_sum (hdiam S hS a ha))
            _ = 32*R := by simp [hK S hS]; ring
      _ = 32*R*(K.card : ℝ) := by simp [mul_comm]
      _ ≤ 32*R*(Fintype.card V) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (card_image_le (s := Z) (f := B)).trans (card_le_univ Z)

structure Controls (G : SimpleGraph V) (D t : ℝ) (p : Family V) : Prop where
  out : (p.out.card : ℝ) ≤ 16 * t * Fintype.card V
  lost : ((∑ a ∈ p.out, G.degree a : ℕ) : ℝ) ≤ 33 * t * Fintype.card V * D
  cost : (p.cost G : ℝ) ≤ 704 * t * Fintype.card V * D

/-- A quantitative extraction, with `t` chosen after all aggregate errors are known. -/
theorem extract (h : RowFacts r) {D t : ℝ} (hD : 0 < D)
    (hmac : Real.sqrt (Fintype.card V) ≤ D) (ht : 0 < t) (hs : t*D ≤ D/1000)
    (hbudget : ∑ a, deviation h D a ≤ (t*(Fintype.card V : ℝ))*(t*D))
    (hmissing : (r.missing : ℝ) ≤ t*(Fintype.card V : ℝ)) :
    ∃ p : Family V, Controls G D t p := by
  let k := t * (Fintype.card V : ℝ)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have htD : 0 < t*D := mul_pos ht hD
  have hb' : ∑ a, deviation h D a ≤ k*D := hbudget.trans (mul_le_mul_of_nonneg_left (by linarith : t*D ≤ D) hk)
  let T := regular h D t
  let A := univ \ T
  let L := univ.filter (fun a => D/2 < leak r T a)
  let E := (A ∪ L) ∪ holes r
  let Z := univ \ E
  have hA : (A.card : ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ htD
    calc (A.card : ℝ)*(t*D) = ∑ _a ∈ A, t*D := by simp
      _ ≤ ∑ a ∈ A, deviation h D a := by
        apply sum_le_sum; intro a ha
        exact le_of_lt (lt_of_not_ge (fun he => (mem_sdiff.mp ha).2 (mem_regular.mpr he)))
      _ ≤ ∑ a, deviation h D a := sum_le_univ_sum_of_nonneg (dev_nonneg h D)
      _ ≤ _ := hbudget
  have hleak : ∑ a, leak r T a ≤ 7*k*D := by
    calc ∑ a, leak r T a = ∑ b ∈ A, rowMass r b := by
          unfold leak; rw [sum_comm]
          apply sum_congr rfl; intro b hb
          rw [mass_eq]; apply sum_congr rfl; intro a ha; exact wt_comm r a b
      _ ≤ ∑ b ∈ A, (6*D + deviation h D b) := by
        apply sum_le_sum; intro b _; linarith only [(abs_le.mp (dev_mass h D b)).2]
      _ = (A.card : ℝ)*(6*D) + ∑ b ∈ A, deviation h D b := by simp [sum_add_distrib]
      _ ≤ k*(6*D) + k*D := add_le_add (mul_le_mul_of_nonneg_right hA (by positivity))
        ((sum_le_univ_sum_of_nonneg (dev_nonneg h D)).trans hb')
      _ = _ := by ring
  have hL : (L.card : ℝ) ≤ 14*k := by
    apply le_of_mul_le_mul_right _ (half_pos hD)
    calc (L.card : ℝ)*(D/2) = ∑ _a ∈ L, D/2 := by simp
      _ ≤ ∑ a ∈ L, leak r T a := sum_le_sum (fun a ha => le_of_lt (mem_filter.mp ha).2)
      _ ≤ ∑ a, leak r T a := sum_le_univ_sum_of_nonneg (leak_nonneg r T)
      _ ≤ 7*k*D := hleak
      _ = _ := by ring
  have hE : (E.card : ℝ) ≤ 16*k := by
    have h1 : E.card ≤ A.card + L.card + (holes r).card :=
      (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    have h2 : (holes r).card ≤ r.missing := card_holes r
    have h3 : (E.card : ℝ) ≤ A.card + (L.card : ℝ) + (holes r).card := by exact_mod_cast h1
    have h4 : ((holes r).card : ℝ) ≤ r.missing := by exact_mod_cast h2
    change (r.missing : ℝ) ≤ k at hmissing
    linarith
  have typical (a : V) (ha : a ∈ Z) : a ∈ T ∧ leak r T a ≤ D/2 ∧ a ∉ holes r := by
    have hnot := (mem_sdiff.mp ha).2
    change a ∉ (A ∪ L) ∪ holes r at hnot
    have hA' : a ∉ A := fun e => hnot (mem_union_left _ (mem_union_left _ e))
    have hL' : a ∉ L := fun e => hnot (mem_union_left _ (mem_union_right _ e))
    refine ⟨?_,?_,fun e => hnot (mem_union_right _ e)⟩
    · by_contra he; exact hA' (mem_sdiff.mpr ⟨mem_univ _,he⟩)
    · exact le_of_not_gt (fun he => hL' (mem_filter.mpr ⟨mem_univ _,he⟩))
  obtain ⟨p,hcover,hcost⟩ := pack_balls (G := G) (R := 22*t*D) (by positivity)
    (show Z ⊆ T from fun a ha => (typical a ha).1)
    (fun a ha => inner_big hD ht hs (typical a ha).1 (typical a ha).2.1)
    (fun a ha => outer_small hD hmac ht hs (typical a ha).1 (typical a ha).2.2)
  have hout : (p.out.card : ℝ) ≤ 16*k := by
    refine le_trans (b := (E.card : ℝ)) ?_ hE
    exact_mod_cast card_le_card (show p.out ⊆ E by
      intro a ha; by_contra he
      exact (mem_sdiff.mp ha).2 (hcover (mem_sdiff.mpr ⟨mem_univ _,he⟩)))
  refine ⟨p,⟨by dsimp [k] at hout; linarith, ?_, by linarith only [hcost]⟩⟩
  simp only [Nat.cast_sum]
  calc ∑ a ∈ p.out, (G.degree a : ℝ) ≤ ∑ a ∈ p.out, (2*D + deviation h D a) := by
        apply sum_le_sum; intro a ha; linarith only [(abs_le.mp (dev_deg h D a)).2]
    _ = (p.out.card : ℝ)*(2*D) + ∑ a ∈ p.out, deviation h D a := by simp [sum_add_distrib]
    _ ≤ (16*k)*(2*D) + k*D := add_le_add (mul_le_mul_of_nonneg_right hout (by positivity))
      ((sum_le_univ_sum_of_nonneg (dev_nonneg h D)).trans hb')
    _ = _ := by dsimp [k]; ring

end E713.Port.Clustering
