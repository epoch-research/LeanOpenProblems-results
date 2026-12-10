import Submission.RouteLayoutHeavy

/-! Incidence mass estimates, and the elementary obstruction to packing records
around a pivot: a bounded cover of the records forces many colliding pairs. -/
namespace Erdos713.Routing.LayoutProof
open Finset
set_option backward.isDefEq.respectTransparency false

def massDen (q c : ℕ) := 4*(2*q*c)^2
def edgeDen (q c K : ℕ) := 32*massDen q c*K

/-- Either the star contains a disjoint packing, or one of the labels of a
maximal packing occurs frequently. Each pair containing that label collides. -/
lemma pack_or_collide {W V : Type*} [DecidableEq V] (T : Finset W) (F : W → Finset V)
    (b f : ℕ) (pos : ∀ x ∈ T, (F x).Nonempty) (size : ∀ x ∈ T, (F x).card ≤ f) :
    (∃ M ⊆ T, b ≤ M.card ∧ (M : Set W).PairwiseDisjoint F) ∨
      T.card^2 ≤ (b*f)^2*(pairs T (fun x y ↦ ¬Disjoint (F x) (F y))).card := by
  classical
  obtain ⟨M,hMT,sep,covers⟩ := maximal_pack T F pos
  by_cases hM : b ≤ M.card
  · exact Or.inl ⟨M,hMT,hM,sep⟩
  right
  rcases T.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  let Z := M.biUnion F
  have hz : Z.card ≤ b*f := (card_biUnion_le_card_mul _ _ _ (fun i hi ↦ size i (hMT hi))).trans (Nat.mul_le_mul_right _ (le_of_not_ge hM))
  have hit (x : W) (h : x ∈ T) : ∃ z ∈ Z, z ∈ F x := by
    obtain ⟨z,hf,hz⟩ := not_disjoint_iff.mp (covers x h); exact ⟨z,hz,hf⟩
  obtain ⟨z₀,hz₀,-⟩ := hit x hx
  let r := fun x z ↦ z ∈ F x
  obtain ⟨z,hzZ,hmax⟩ := exists_max_image Z (fun z ↦ (T.bipartiteBelow r z).card) ⟨z₀,hz₀⟩
  let N := T.bipartiteBelow r z
  have ht : T.card ≤ Z.card*N.card := by
    simpa using card_mul_le_card_mul r (s := T) (t := Z) (m := 1) (n := N.card)
      (fun x hx ↦ by obtain ⟨v,hv,hvx⟩ := hit x hx; exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hvx⟩⟩) hmax
  have hsub : N ×ˢ N ⊆ pairs T (fun x y ↦ ¬Disjoint (F x) (F y)) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hiT,hiz⟩ := mem_filter.mp hi
    obtain ⟨hjT,hjz⟩ := mem_filter.mp hj
    simp only [pairs,mem_filter,mem_product]
    exact ⟨⟨hiT,hjT⟩,not_disjoint_iff.mpr ⟨z,hiz,hjz⟩⟩
  have hpair : N.card^2 ≤ _ := (sq _).trans_le (by simpa only [card_product] using card_le_card hsub)
  calc
    _ ≤ ((b*f)*N.card)^2 := Nat.pow_le_pow_left (ht.trans (Nat.mul_le_mul_right _ hz)) _
    _ = _ := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ hpair

namespace Env
variable {W : Type*} [Fintype W] [DecidableEq W] (L : Env W)

/-- Second moment of pool loads on all but `O(d)` forbidden pivots. -/
lemma lower_mass {d q c D u : ℕ} (hd : 0 < d) (hW : Fintype.card W ≤ 4*d^2)
    (cap : ∀ x, (Nbh L.H x).card ≤ D*d) (big : ∀ x ∈ L.X, d ≤ c*(L.U x).card)
    {S : Finset W} (hS : S ⊆ L.X) (many : d^2 ≤ q*S.card) (Z : Finset W)
    (hZ : Z.card ≤ u*d) (large : 2*q*c*u*D ≤ d) :
    d^4 ≤ massDen q c * ∑ v ∈ univ \ Z, (L.star S v).card^2 := by
  classical
  let f := fun v ↦ (L.star S v).card
  have hinc : d*S.card ≤ c*∑ v, f v := calc
    _ = ∑ _x ∈ S, d := by simp [mul_comm]
    _ ≤ ∑ x ∈ S, c*(L.U x).card := sum_le_sum fun x hx ↦ big x (hS hx)
    _ = c*∑ v, f v := by
      rw [← mul_sum]; congr 1
      let r := fun x v ↦ v ∈ L.U x
      have ha (x : W) : univ.bipartiteAbove r x = L.U x := by ext; simp [bipartiteAbove,r]
      simpa only [ha,f,star,bipartiteBelow,r] using (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := univ) r)
  have hzinc : (∑ v ∈ Z, f v) ≤ (u*D)*d^2 := calc
    _ ≤ Z.card*(D*d) := sum_le_card_nsmul _ _ _ fun v _ ↦ (card_le_card (L.star_sub hS v)).trans (cap v)
    _ ≤ (u*d)*(D*d) := Nat.mul_le_mul_right _ hZ
    _ = _ := by ring
  let s := ∑ v ∈ univ \ Z, f v
  have hsum : (∑ v, f v) = s + ∑ v ∈ Z, f v := (sum_sdiff (f := f) (subset_univ Z)).symm
  have h1 : d^3 ≤ (q*c)*(s+(u*D)*d^2) := calc
    d^3 = d*d^2 := by ring
    _ ≤ d*(q*S.card) := Nat.mul_le_mul_left _ many
    _ = q*(d*S.card) := by ring
    _ ≤ q*(c*∑ v, f v) := Nat.mul_le_mul_left _ hinc
    _ ≤ _ := by rw [hsum,mul_assoc]; gcongr
  have h2 := Nat.mul_le_mul_right (d^2) large
  have h3 : d^3 ≤ (2*q*c)*s := by nlinarith only [h1,h2]
  have hcs : s^2 ≤ (4*d^2)*∑ v ∈ univ \ Z, f v^2 :=
    (sq_sum_le_card_mul_sum_sq (s := univ \ Z) (f := f)).trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans hW))
  apply Nat.le_of_mul_le_mul_right (c := d^2) _ (by positivity)
  calc
    d^4*d^2 = (d^3)^2 := by ring
    _ ≤ ((2*q*c)*s)^2 := Nat.pow_le_pow_left h3 _
    _ = (2*q*c)^2*s^2 := mul_pow ..
    _ ≤ (2*q*c)^2*((4*d^2)*∑ v ∈ univ \ Z, f v^2) := Nat.mul_le_mul_left _ hcs
    _ = _ := by dsimp [massDen,f]; ring

/-- Bounded rich mass and the second moment force a dense unweighted relation
of pairs with a common connector. -/
lemma many_meeting {d q c D K : ℕ} (hd : 0 < d) (hW : Fintype.card W ≤ 4*d^2)
    (cap : ∀ x, (Nbh L.H x).card ≤ D*d) (big : ∀ x ∈ L.X, d ≤ c*(L.U x).card)
    (many : d^2 ≤ q*L.X.card)
    (small : 2*massDen q c*(∑ v : W, (pairs (L.star L.X v) (fun x y ↦ K ≤ L.k x y)).card) ≤ d^4) :
    (4*d^2)^2 ≤ edgeDen q c K*(pairs L.X (fun x y ↦ 0 < L.k x y)).card := by
  classical
  let r := fun x y ↦ 0 < L.k x y
  have full (v : W) : pairs (L.star L.X v) r = L.star L.X v ×ˢ L.star L.X v := by
    ext ⟨x,y⟩; simp only [pairs,mem_filter,mem_product,and_iff_left_iff_imp]
    rintro ⟨hx,hy⟩; exact card_pos.mpr ⟨v,mem_inter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩⟩
  have hlo := L.lower_mass (u := 0) hd hW cap big Subset.rfl many ∅ (by simp) (by simp)
  have hsplit := L.mass_split Subset.rfl r K
  simp only [full,card_product,← sq] at hsplit
  simp only [sdiff_empty] at hlo
  have hu := hlo.trans (Nat.mul_le_mul_left _ hsplit)
  change _ ≤ edgeDen q c K*(pairs L.X r).card
  unfold edgeDen
  nlinarith only [hu,small]

end Env
end Erdos713.Routing.LayoutProof
