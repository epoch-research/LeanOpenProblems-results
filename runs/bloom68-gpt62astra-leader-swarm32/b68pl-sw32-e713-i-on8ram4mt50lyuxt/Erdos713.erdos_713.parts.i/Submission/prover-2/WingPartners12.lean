import Submission.BookCount12

namespace Erdos713.BookCount
open Finset Fintype SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Partner sets used in the weighted moment argument, including the center itself. -/
noncomputable def partners (G : SimpleGraph V) (T : ℕ) (i : V) : Finset V :=
  insert i (univ.filter (fun j => high G T i j))

@[simp] theorem mem_partners {G : SimpleGraph V} {T : ℕ} {i j : V} :
    j ∈ partners G T i ↔ j = i ∨ high G T i j := by simp [partners]

theorem mem_partners_comm (G : SimpleGraph V) (T : ℕ) (i j : V) :
    j ∈ partners G T i ↔ i ∈ partners G T j := by
  rw [mem_partners,mem_partners,high_comm G T i j]; exact or_congr_left eq_comm

@[simp] theorem center_mem_partners (G : SimpleGraph V) (T : ℕ) (i : V) : i ∈ partners G T i := by simp

theorem mem_partners_of_codeg {G : SimpleGraph V} {T : ℕ} {i j : V} (h : T < codeg G i j) :
    j ∈ partners G T i := by
  by_cases heq : i=j
  · simp [heq]
  · exact mem_partners.mpr (Or.inr ⟨heq,h⟩)

theorem cn_eq_inter (G : SimpleGraph V) (i j : V) : cn G i j = nbr G i ∩ nbr G j := by ext; simp

theorem adj_inter_partners {G : SimpleGraph V} (T : ℕ) {i x : V} (e : G.Adj i x) :
    nbr G x ∩ partners G T i = insert i (wing G T i x) := by
  ext a
  simp only [mem_inter,mem_nbr,mem_partners,mem_insert, mem_wing]
  constructor
  · rintro ⟨hx,h|h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  · rintro (rfl|⟨hx,h⟩)
    · exact ⟨e.symm,Or.inl rfl⟩
    · exact ⟨hx,Or.inr h⟩

theorem card_adj_inter_partners {G : SimpleGraph V} (T : ℕ) {i x : V} (e : G.Adj i x) :
    #(nbr G x ∩ partners G T i) = 1 + #(wing G T i x) := by
  have hn : i ∉ wing G T i x := fun h => (mem_wing.mp h).2.1 rfl
  simp [adj_inter_partners T e,hn,Nat.add_comm]

theorem Good.cn_subset_partners {G : SimpleGraph V} {T : ℕ} {x i y : V} (hg : Good G T x i y) :
    cn G x y ⊆ partners G T i := by
  intro j hj
  by_cases h : j = i
  · simp [h]
  · exact mem_partners.mpr (Or.inr ⟨Ne.symm h,hg.2.2 j hj h⟩)

/-- Defective partners in the incidence orientation used by the stability argument. -/
noncomputable def badPartners (G : SimpleGraph V) (T : ℕ) (i x : V) : Finset V :=
  {y ∈ nbr G i | ¬ (nbr G x ∩ nbr G y ⊆ partners G T i)}

theorem badPartners_subset (G : SimpleGraph V) (T : ℕ) (i x : V) :
    badPartners G T i x ⊆ bad G T x i := by
  intro y h
  obtain ⟨hy,hy'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hy, fun hg => hy' (cn_eq_inter G x y ▸ hg.cn_subset_partners)⟩

theorem badPartners_le {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T)
    {i x : V} (hix : G.Adj i x) : #(badPartners G T i x) ≤ 1+r+4*r*T :=
  (Finset.card_le_card (badPartners_subset G T i x)).trans (bad_le hf hT hix.symm)

theorem esum_badPartners_le {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T) :
    esum G (fun i x => #(badPartners G T i x)) ≤ (1+r+4*r*T) * arcCount G := by
  rw [← esum_const]; exact esum_mono (fun _ _ => badPartners_le hf hT)

/-- Incidence-form moments in the exact `N,P` orientation. -/
theorem esum_partner_counts (G : SimpleGraph V) (T : ℕ) :
    esum G (fun i x => #(nbr G x ∩ partners G T i)) =
      arcCount G + esum G (fun i x => #(wing G T i x)) := by
  have heq : esum G (fun i x => #(nbr G x ∩ partners G T i)) = esum G (fun i x => 1 + #(wing G T i x)) := by
    unfold esum
    apply Finset.sum_congr rfl; intro i _; exact Finset.sum_congr rfl (fun x hx => card_adj_inter_partners T (mem_nbr.mp hx))
  rw [heq,esum_add]; rfl

end
end Erdos713.BookCount
