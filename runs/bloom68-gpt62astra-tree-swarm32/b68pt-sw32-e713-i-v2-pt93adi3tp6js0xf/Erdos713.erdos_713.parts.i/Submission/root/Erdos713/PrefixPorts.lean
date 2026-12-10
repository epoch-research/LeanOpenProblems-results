import Submission.Erdos713.ChooseTrace
import Submission.Erdos713.GraphNear

/-! One-slice budgets for the clean-prefix induction. -/
open scoped Classical
set_option linter.unusedSectionVars false
namespace E713.Fine
open RunKernel PPath Finset
variable {V W : Type*} [Fintype V] [DecidableEq V] [dw : DecidableEq W]
noncomputable section

abbrev Gate (V : Type*) := V × (V×V×V)

def slot (g : Gate V) : Pattern.Cell → V
  | .value => g.1
  | .center => g.2.2.2
  | .wing false => g.2.1
  | .wing true => g.2.2.1

theorem slot_inj (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    (a : V) (g : Gate V) (h : 0 < P D K Δ pin near a g.1 g.2) : Function.Injective (slot g) ∧ ∀w∈mr pin g,g.1∉near w := by
  cases (Subsingleton.elim (fun a b:W=>Classical.propDecidable (a=b)) dw)
  obtain ⟨b,u,v,x⟩ := g
  obtain ⟨sh,good⟩ := Wedge.strongRecord_support D h
  have hn := sh.nodup
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,false_or, not_or,and_true] at hn
  refine ⟨?_,?_⟩
  swap
  · intro w hw; apply (good w _).2
    exact hw
  intro i j hh
  cases i with
  | value => cases j with
    | value => rfl
    | center => exact (hn.2.1.2.2.1 hh).elim
    | wing s => cases s <;> simp [slot] at hh <;> grind
  | center => cases j with
    | center => rfl
    | value => exact (hn.2.1.2.2.1 hh.symm).elim
    | wing s => cases s <;> simp [slot] at hh <;> grind
  | wing s => cases j with
    | value => cases s <;> simp [slot] at hh <;> grind
    | center => cases s <;> simp [slot] at hh <;> grind
    | wing t => cases s <;> cases t <;> first | rfl | simp [slot] at hh <;> grind

lemma prefix_width {ℓ:ℕ} (pin : V→V→Finset W) (hp : ∀ x u,(pin x u).card ≤ ℓ) (g : Gate V) : (mr pin g).card ≤ 2*ℓ := by
  apply (card_union_le _ _).trans
  have := hp g.2.2.2 g.2.1; have := hp g.2.2.2 g.2.2.1; omega

def sw (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V) (a:V)(g:Gate V) :=
  P D K Δ pin near a g.1 g.2

theorem sw_nonneg (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V) (a:V)(g:Gate V) :
    0 ≤ sw D K Δ pin near a g := Wedge.strongRecord_nonneg ..

lemma sw_row (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V) (hS : Bi (A D Δ)) (a:V) :
    ∑g : Gate V,sw D K Δ pin near a g ≤ 1 := by
  rw [Fintype.sum_prod_type]
  exact (Bi.of_dom (fun x y=>Wedge.mass_strong_nonneg D K Δ pin near x y) (mass_dom D K Δ pin near) (hS.pow 2)).rows a

lemma slot_hit (g : Gate V) (c:Pattern.Cell) : coreHit (slot g c) g.1 g.2 := by
  cases c with
  | value => exact .inl rfl
  | center => exact .inr (.inr (.inr rfl))
  | wing f => cases f <;> first | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl))

lemma prefix_core (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    {σ : ℝ} (hS : Bi (A D Δ)) (hp : ∀x y,A D Δ x y≤σ) (a:V) (c:Pattern.Cell) (z:V) :
    event (sw D K Δ pin near a) (fun g=>slot g c=z) ≤ (1+3*(K:ℝ))*σ := by
  have h := PortLight.core_row (P D K Δ pin near) (Wedge.strongRecord_nonneg D K Δ pin near) (A D Δ) hS.nn hS.rows
    a K (Nat.cast_nonneg K) (forward_ports D K Δ pin near a) σ hp (fun b=> by
      rw [←pow_two]; exact mass_dom D K Δ pin near a b) z
  have hh : event (sw D K Δ pin near a) (fun g=>coreHit z g.1 g.2) =
      PortLight.rsum (PortLight.mass (P D K Δ pin near * fun _ b r=>PortLight.core z b r)) a := by
    simp only [event,Fintype.sum_prod_type,PortLight.rsum,PortLight.mass,Pi.mul_apply,PortLight.core,PortLight.mark,mul_ite,mul_one,mul_zero]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro v _; apply sum_congr rfl; intro x _
    unfold coreHit; split_ifs <;> rfl
  exact (event_mono (sw_nonneg D K Δ pin near a) (fun g hg=> hg ▸ slot_hit g c)).trans (hh ▸ h)

lemma prefix_out (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    {σ : ℝ} (hS : Bi (A D Δ)) (hp : ∀x y,A D Δ x y≤σ) (a z:V) :
    event (sw D K Δ pin near a) (fun g=>g.1=z) ≤ σ := by
  have h : event (sw D K Δ pin near a) (fun g=>g.1=z) = mass (P D K Δ pin near) a z := by
    simp only [event,Fintype.sum_prod_type,sw,sum_ite_irrel,sum_const_zero,Finset.sum_ite_eq',mem_univ,if_true,mass]
  rw [h]
  apply (mass_dom D K Δ pin near a z).trans
  rw [pow_two]
  exact PortLight.square_cap (A D Δ) hS.nn hS.rows σ hp a z

lemma prefix_mark (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V→V→Finset W) (near : W→Finset V)
    {τ ρ : ℝ} (hS : Bi (A D Δ)) (N : W→V→Prop) (hg : ∀x u w,w∈pin x u→N w x ∨ N w u)
    (h₂ : ∀w,∀a,push (A D Δ^2) (fun z=>PortLight.mark (N w z)) a ≤ρ)
    (h₁ : ∀w a,a∉near w→push (A D Δ) (fun z=>PortLight.mark (N w z)) a ≤τ)
    (a:V) (w:W) (hl:a∉near w) :
    event (sw D K Δ pin near a) (fun g=>w∈mr pin g) ≤ (2*(K:ℝ))*(τ+ρ) := by
  cases (Subsingleton.elim (fun a b:W=>Classical.propDecidable (a=b)) dw)
  have h := PortLight.gate_row (P D K Δ pin near) (Wedge.strongRecord_nonneg D K Δ pin near) (A D Δ) hS.nn hS.rows
    a K (Nat.cast_nonneg K) (forward_ports D K Δ pin near a) pin w (N w) (fun x u=>hg x u w)
  have hh : event (sw D K Δ pin near a) (fun g=>w∈mr pin g) =
      PortLight.rsum (PortLight.mass (P D K Δ pin near * fun _ _ r=>PortLight.gate pin w r)) a := by
    simp only [event,Fintype.sum_prod_type,PortLight.rsum,PortLight.mass,Pi.mul_apply,PortLight.gate,mr,PortLight.mark,mul_ite,mul_one,mul_zero]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro v _; apply sum_congr rfl; intro x _
    by_cases ha : w ∈ pin x u ∪ pin x v <;> simp [ha,sw]
  rw [hh]; apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (h₁ w a hl)
  rw [←pow_two]; exact h₂ w a

end
end E713.Fine
