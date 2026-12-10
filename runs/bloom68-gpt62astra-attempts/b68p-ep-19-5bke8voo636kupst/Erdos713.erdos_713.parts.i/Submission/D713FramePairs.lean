import Submission.D713BookUpper

/-! The square-free pair budget, with degree variance and ordinary adjacencies
charged on the same scale. Cap degrees by retaining a list at each end of an
edge; the number of one-sided deletions bounds the edge loss. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Frame
open Finset SimpleGraph Filter BookBounds
open scoped Classical Topology
noncomputable section
variable {V : Type*}

def OK (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

theorem OK.symm {G : SimpleGraph V} {x y : V} (h : OK G x y) : OK G y x := by
  obtain ⟨hn,ha,z,hx,hy⟩ := h
  exact ⟨hn.symm,fun h ↦ ha h.symm,z,hy,hx⟩

variable [Fintype V]
def bad (G : SimpleGraph V) := univ.filter fun p : V × V ↦ ¬ OK G p.1 p.2

variable {n : ℕ}
def variance (G : SimpleGraph (Fin n)) := ∑ x, (((nbr G x).card : ℝ) - radius n)^2

theorem budget (G : SimpleGraph (Fin n)) (sqf : SquareFree G) :
    ((bad G).card : ℝ) + variance G ≤ 2*(n:ℝ)^2 - 4*radius n*G.edgeFinset.card + 4*G.edgeFinset.card := by
  let W (v : Fin n) := (nbr G v).offDiag
  let U := univ.biUnion W
  let A := univ.biUnion fun v ↦ {v} ×ˢ nbr G v
  have disj : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint W := by
    intro v _ w _ h; apply Finset.disjoint_left.mpr; intro p hv hw
    obtain ⟨av,bv,ne⟩ := mem_offDiag.mp hv
    obtain ⟨aw,bw,_⟩ := mem_offDiag.mp hw
    exact h (sqf ne (mem_nbr.mp av).symm (mem_nbr.mp bv).symm (mem_nbr.mp aw).symm (mem_nbr.mp bw).symm)
  have hu : (U.card : ℝ) = (∑ v, ((nbr G v).card:ℝ)^2) - 2*G.edgeFinset.card := by
    rw [show U.card = ∑ v, (W v).card from card_biUnion disj,Nat.cast_sum]
    have term (v) : ((W v).card:ℝ) = ((nbr G v).card:ℝ)^2 - (nbr G v).card := by
      dsimp only [W]; rw [offDiag_card,Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul,sq]
    simp only [term,sum_sub_distrib,← Nat.cast_sum,nbr_handshake,Nat.cast_mul,Nat.cast_ofNat]
  have ha : A.card ≤ 2*G.edgeFinset.card := card_biUnion_le.trans (by simp [nbr_handshake])
  have hb : bad G ⊆ (univ \ U) ∪ A := by
    intro p hp
    by_cases hu : p ∈ U
    · obtain ⟨z,_,hz⟩ := mem_biUnion.mp hu
      obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hz
      have adj : G.Adj p.1 p.2 := by
        by_contra h; exact (mem_filter.mp hp).2 ⟨hn,h,z,(mem_nbr.mp hx).symm,(mem_nbr.mp hy).symm⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p.1,mem_univ _,mem_product.mpr ⟨by simp,mem_nbr.mpr adj⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hu⟩)
  have less := (card_le_card hb).trans (card_union_le ..)
  have sizes : (univ \ U).card + U.card = n^2 := by simpa [sq] using card_sdiff_add_card_eq_card (subset_univ U)
  have total : ((bad G).card:ℝ) + U.card ≤ (n:ℝ)^2 + 2*G.edgeFinset.card := by
    exact_mod_cast (show (bad G).card + U.card ≤ n^2 + 2*G.edgeFinset.card by omega)
  have term (x) : (((nbr G x).card:ℝ)-radius n)^2 = ((nbr G x).card:ℝ)^2 - 2*radius n*(nbr G x).card + n := by nlinarith only [radius_sq n]
  simp only [variance,term,sum_add_distrib,sum_sub_distrib,← mul_sum,← Nat.cast_sum,nbr_handshake,Nat.cast_mul,Nat.cast_ofNat,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  nlinarith only [hu,total]

/-- Endpoints keep lists of length at most `D`; an edge needs mutual consent. -/
theorem trim (G : SimpleGraph (Fin n)) {D : ℕ} (hD : radius n ≤ D) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ x, (nbr H x).card ≤ D) ∧
      ((G.edgeFinset.card:ℝ)-H.edgeFinset.card)^2 ≤ n*variance G := by
  choose L hsub hsize using fun v : Fin n ↦ exists_subset_card_eq (min_le_left (nbr G v).card D)
  let H : SimpleGraph (Fin n) := {
    Adj := fun x y ↦ y ∈ L x ∧ x ∈ L y
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun x h ↦ (mem_nbr.mp (hsub x h.1)).ne rfl⟩ }
  let : DecidableRel H.Adj := fun _ _ ↦ Classical.propDecidable _
  have leH : H ≤ G := fun x _ h ↦ mem_nbr.mp (hsub x h.1)
  refine ⟨H,leH,fun x ↦ (card_le_card (show nbr H x ⊆ L x from fun _ h ↦ (mem_nbr.mp h).1)).trans ((hsize x).le.trans (min_le_right ..)),?_⟩
  let f (x y : Fin n) : ℕ := if y ∉ L x then 1 else 0
  let g (x y : Fin n) : ℕ := if H.Adj x y then 1 else 0
  have h1 (x y) : 1 ≤ g x y + (f x y + f y x) := by simp only [g,H,f]; split_ifs <;> simp_all
  have fsum (x) : ∑ y ∈ nbr G x, f x y = (nbr G x).card - (L x).card := by
    rw [← card_sdiff_of_subset (hsub x)]
    have eq : (nbr G x).filter (fun y ↦ y ∉ L x) = nbr G x \ L x := by ext; simp
    rw [← eq,card_filter]
  have gsum (x) : ∑ y ∈ nbr G x, g x y = (nbr H x).card := by
    have eq : (nbr G x).filter (H.Adj x) = nbr H x := by ext y; simp; exact fun h ↦ leH h
    rw [← eq,card_filter]
  have h := sum_le_sum (s := univ) fun x _ ↦ sum_le_sum (s := nbr G x) fun y _ ↦ h1 x y
  simp only [sum_const,smul_eq_mul,mul_one,sum_add_distrib,gsum,nbr_handshake] at h
  rw [nbr_swap G (fun y x ↦ f x y)] at h
  simp only [fsum] at h
  have loss : G.edgeFinset.card ≤ H.edgeFinset.card + ∑ x, ((nbr G x).card - (L x).card) := by omega
  let a (x : Fin n) := |((nbr G x).card:ℝ)-radius n|
  have per (x) : (((nbr G x).card - (L x).card : ℕ):ℝ) ≤ a x := by
    rw [hsize]; by_cases h : (nbr G x).card ≤ D
    · simp only [min_eq_left h,tsub_self,Nat.cast_zero]; exact abs_nonneg _
    · rw [min_eq_right (by omega),Nat.cast_sub (by omega)]; exact (sub_le_sub_left hD _).trans (le_abs_self _)
  have le : (G.edgeFinset.card:ℝ)-H.edgeFinset.card ≤ ∑ x, a x := by
    have := (Nat.cast_le (α := ℝ)).mpr loss; push_cast at this
    linarith only [this,sum_le_sum (s := univ) (fun x _ ↦ per x)]
  have nn : (0:ℝ) ≤ G.edgeFinset.card - (H.edgeFinset.card:ℝ) := sub_nonneg.mpr (by exact_mod_cast card_le_card (edgeFinset_mono leH))
  exact (pow_le_pow_left₀ nn le 2).trans (by simpa [variance,a,sq_abs] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := a)))

def order (n : ℕ) := ⌈radius n⌉₊
theorem radius_le_order (n : ℕ) : radius n ≤ order n := Nat.le_ceil _

theorem order_ratio : Tendsto (fun n ↦ (order n:ℝ)/radius n) atTop (𝓝 1) := by
  have lim := (radius_top.const_div_atTop 1).const_add 1
  rw [add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim <;> filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  · exact (one_le_div (radius_pos hn)).mpr (radius_le_order n)
  · calc (order n:ℝ)/radius n ≤ (radius n+1)/radius n := div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ))).le (radius_pos hn).le
         _ = _ := by rw [add_div,div_self (radius_pos hn).ne']

theorem order_top : Tendsto order atTop atTop := tendsto_nat_ceil_atTop.comp radius_top

theorem budget_normal {G : SimpleGraph (Fin n)} (hn : 0 < n) (sqf : SquareFree G) :
    ((bad G).card + variance G)/(n:ℝ)^2 ≤ 2-4*score G+4*score G/radius n := by
  have hn' : (0:ℝ) < n := by positivity
  have hr := radius_pos hn
  rw [score_fin]; field_simp
  rw [radius_sq]
  have h := mul_le_mul_of_nonneg_right (budget G sqf) hn'.le
  nlinarith only [h,congrArg (fun z : ℝ ↦ 2*(n:ℝ)^2*z) (radius_sq n)]

end
end D713.Frame
