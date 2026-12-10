import Submission.EG184.PaymentClass

/-!
# Uniform payment on a small vertex bin

`EG184.bin_payment` needs only the displayed order and expansion bounds.
The two main classes are paid from disjoint pools. After subtracting exactly
the paid edges, every remaining edge not internal to the bin union must be a
reserved spoke. Thus at most `20 N` singleton payments accompany the `2 N`
path payments. The graph on the bin union keeps *all* unpaid internal edges.
-/

open SimpleGraph Finset
namespace EG184
namespace Payment
variable {V : Type*} [Fintype V]

private theorem val_union {α : Type*} [DecidableEq α] (S T : Finset α) (h : Disjoint S T) :
    (S ∪ T).val = S.val + T.val := by rw [← disjUnion_eq_union _ _ h, disjUnion_val]

open Classical in
/-- Combine the two exact payments. No monotonicity of cycle partition cost
under edge deletion is needed (and none is assumed). -/
private theorem settle (J : SimpleGraph V) (A : Finset V) (R M₀ M₁ C₀ C₁ : Finset (Sym2 V))
    (hm : M₀ ∪ M₁ = J.edgeFinset \ (A.sym2 ∪ R)) (hdm : Disjoint M₀ M₁)
    (hC : C₀ ∪ C₁ ⊆ J.edgeFinset) (hdc : Disjoint C₀ C₁) (hr : C₀ ∪ C₁ ⊆ A.sym2 ∪ R)
    (h₀ : cost (M₀.val + C₀.val) ≤ Fintype.card V) (h₁ : cost (M₁.val + C₁.val) ≤ Fintype.card V)
    (hR : R.card ≤ 20*Fintype.card V) : ∃ H : SimpleGraph A, q J ≤ q H + 22*Fintype.card V := by
  classical
  let P := (M₀ ∪ M₁) ∪ (C₀ ∪ C₁)
  let L := J.edgeFinset \ P
  obtain ⟨hM,hmiss⟩ := subset_sdiff.mp hm.le
  have hp : P ⊆ J.edgeFinset := union_subset hM hC
  have hpval : P.val = (M₀.val + C₀.val) + (M₁.val + C₁.val) := by
    dsimp only [P]
    rw [val_union _ _ (hmiss.mono_right hr),val_union _ _ hdm,val_union _ _ hdc]; ac_rfl
  have hrem : L \ A.sym2 ⊆ R := by
    intro e he
    obtain ⟨hel,hout⟩ := mem_sdiff.mp he
    obtain ⟨hej,hnp⟩ := mem_sdiff.mp hel
    by_contra hnr
    have hm' : e ∈ M₀ ∪ M₁ := hm ▸ mem_sdiff.mpr ⟨hej,fun h ↦ (mem_union.mp h).elim hout hnr⟩
    exact hnp (mem_union_left _ hm')
  have eqn : J.edgeFinset.val = ((M₀.val + C₀.val) + (M₁.val + C₁.val)) + L.val := by
    rw [← hpval, ← val_union _ _ disjoint_sdiff_self_right,union_sdiff_of_subset hp]
  obtain ⟨H,hH⟩ := residual_cost J A L sdiff_subset
  refine ⟨H,?_⟩
  rw [q_eq_cost_edgeFinset J, eqn]
  have hc := (card_le_card hrem).trans hR
  have hmain := cost_add_le (M₀.val + C₀.val) (M₁.val + C₁.val)
  have hsum := cost_add_le ((M₀.val + C₀.val) + (M₁.val + C₁.val)) L.val
  omega

open Classical in
private theorem pool_in_mask {J : SimpleGraph V} {B A : Finset V} {k : ℕ} (s : Access J k B)
    {R : Finset (Sym2 V)} (hB : B ⊆ A) (hs : s.spokes ⊆ R) : s.pool ⊆ A.sym2 ∪ R :=
  union_subset (hs.trans subset_union_right) (inter_subset_right.trans ((sym2_mono hB).trans subset_union_left))

end Payment

open Payment

/-- Uniform expander payment: there is a graph on at most `k^94` bin
vertices whose partition cost pays for `J` up to `22` parts per vertex. -/
theorem bin_payment {V : Type*} [Fintype V] (J : SimpleGraph V) {k : ℕ}
    (hk : 10000 ≤ k) (hN : Fintype.card V ≤ k^100) (hN2 : 2 ≤ Fintype.card V)
    (hex : ExpOn J Finset.univ ((k : ℝ)^99)) :
    ∃ (A : Finset V) (H : SimpleGraph A), A.card ≤ k^94 ∧ q J ≤ q H + 22*Fintype.card V := by
  classical
  obtain ⟨B₀,B₁,hd,hsmall,or₀,or₁,s₀,s₁,hs⟩ := exists_setup hk hN hN2 hex
  let A := B₀ ∪ B₁
  let R := s₀.spokes ∪ s₁.spokes
  obtain ⟨G₀,G₁,hG₀,hG₁,hdis,hm⟩ := main_classes J B₀ B₁ R hd
  obtain ⟨C₀,hC₀,h₀⟩ := pay_class s₀ or₀ hk hN hG₀
  obtain ⟨C₁,hC₁,h₁⟩ := pay_class s₁ or₁ hk hN hG₁
  have hr₀ : s₀.pool ⊆ A.sym2 ∪ R := pool_in_mask s₀ subset_union_left subset_union_left
  have hr₁ : s₁.pool ⊆ A.sym2 ∪ R := pool_in_mask s₁ subset_union_right subset_union_right
  have hR : R.card ≤ 20*Fintype.card V := by
    have := card_union_le s₀.spokes s₁.spokes
    have := s₀.card_spokes; have := s₁.card_spokes; dsimp only [R]; omega
  obtain ⟨H,hH⟩ := settle J A R G₀.edgeFinset G₁.edgeFinset C₀ C₁ hm hdis
    (union_subset (hC₀.trans s₀.pool_sub) (hC₁.trans s₁.pool_sub))
    ((pools_disjoint s₀ s₁ hd hs).mono hC₀ hC₁) (union_subset (hC₀.trans hr₀) (hC₁.trans hr₁)) h₀ h₁ hR
  exact ⟨A,H,hsmall,hH⟩

end EG184
