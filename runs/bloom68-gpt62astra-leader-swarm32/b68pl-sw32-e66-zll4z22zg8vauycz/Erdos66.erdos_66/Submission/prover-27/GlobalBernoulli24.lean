import Submission.ErdosChernoff24

/-! Reading a subtable of globally allocated Bernoulli keys, and finite union bounds. -/
noncomputable section
open Finset
namespace Erdos66.Bern
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- Relabel all independent Bernoulli keys by an equivalence. -/
theorem ave_reindex (p : I → ℝ) (e : J ≃ I) (F : (I → Bool) → ℝ) :
    ave p F = ave (p ∘ e) (fun x => F (x ∘ e.symm)) := by
  classical
  unfold ave
  rw [← (e.arrowCongr (Equiv.refl Bool)).sum_comp (fun x => mass p x * F x)]
  apply sum_congr rfl; intro x _
  change mass p (x ∘ e.symm) * F _ = mass (p ∘ e) x * F _
  congr 1; unfold mass
  rw [← e.prod_comp (fun i => bit (p i) ((x ∘ e.symm) i))]; simp

/-- Conditioning on one summand of a sum type. -/
theorem ave_split (p : I ⊕ J → ℝ) (F : ((I ⊕ J) → Bool) → ℝ) :
    ave p F = ave (p ∘ Sum.inr) fun y => ave (p ∘ Sum.inl) fun x => F (Sum.elim x y) := by
  classical
  let _ : DecidableEq (I ⊕ J) := Classical.decEq _
  let e := Equiv.sumArrowEquivProdArrow I J Bool
  unfold ave
  trans ∑ z : (I → Bool) × (J → Bool), mass p (e.symm z) * F (e.symm z)
  · exact (e.symm.sum_comp (fun x => mass p x * F x)).symm
  rw [Fintype.sum_prod_type_right]
  apply sum_congr rfl; intro y _; rw [mul_sum]; apply sum_congr rfl; intro x _
  change mass p (Sum.elim x y) * F (Sum.elim x y) = _
  unfold mass; rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply]; ring

theorem ave_const (p : I → ℝ) (c : ℝ) : ave p (fun _ => c) = c := by
  simpa [ave_one] using ave_scale p c (fun _ => 1)

/-- A finite injective subtable has the prescribed product law. -/
theorem ave_subtable (p : I → ℝ) (f : J → I) (hf : Function.Injective f) (F : (J → Bool) → ℝ) :
    ave p (fun x => F (x ∘ f)) = ave (p ∘ f) F := by
  classical
  let S := Set.range f
  let e : J ⊕ (Sᶜ : Set I) ≃ I :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  have hin (a:J) : e (.inl a) = f a := by simp [e, S]
  have hinv (a:J) : e.symm (f a) = .inl a := (e.symm_apply_eq).2 (hin a).symm
  rw [ave_reindex p e, ave_split]
  have hleft : (p ∘ e) ∘ Sum.inl = p ∘ f := by ext a; simp [hin]
  rw [hleft]; trans ave ((p ∘ e) ∘ Sum.inr) (fun _ => ave (p ∘ f) F)
  · congr 1; ext y; congr 1; ext x; congr 1; ext a; simp [hinv]
  · exact ave_const _ _

/-- Applying `bipartite_tail` inside one global table, even though each target uses
its own two injections and may ignore many table keys. -/
theorem prob_subtables (p : K → ℝ) (f : I → K) (g : J → K)
    (hf : Function.Injective f) (hg : Function.Injective g) (hdisj : ∀ i j, f i ≠ g j)
    (P : (I → Bool) → (J → Bool) → Prop) :
    prob p (fun z => P (z ∘ f) (z ∘ g)) = biprob (p ∘ f) (p ∘ g) P := by
  classical
  let e := Sum.elim f g
  have he : Function.Injective e := Sum.elim_injective.2 ⟨hf,hg,hdisj⟩
  let F (x : I ⊕ J → Bool) := if P (x ∘ Sum.inl) (x ∘ Sum.inr) then (1:ℝ) else 0
  trans ave p (fun z => F (z ∘ e))
  · unfold prob; congr 1
  rw [ave_subtable _ _ he, ave_split]
  unfold biprob prob; rfl

/-- The probabilistic method, for a union of finitely many bad events. -/
theorem exists_avoid_of_sum_lt_one {A : Type*} [Fintype A] (p : I → ℝ) (hp : Valid p)
    (bad : A → (I → Bool) → Prop) (ε : A → ℝ)
    (hε : ∀ a, prob p (bad a) ≤ ε a) (h : ∑ a, ε a < 1) : ∃ x, ∀ a, ¬bad a x := by
  classical
  by_contra hn; push Not at hn
  have : prob p (fun x => ∃ a, bad a x) = 1 := by unfold prob; simp [hn, ave_one]
  linarith [prob_exists_le_sum hp bad, sum_le_sum (s := univ) (fun a _ => hε a)]

end Erdos66.Bern
