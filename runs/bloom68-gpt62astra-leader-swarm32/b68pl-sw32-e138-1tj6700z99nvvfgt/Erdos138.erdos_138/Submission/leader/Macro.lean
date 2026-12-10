import Submission.OrbitTemplates
import Submission.MacroInverse
import Submission.GridInject
import Submission.GridFair
import Submission.Stride7
import Submission.MacroParams

/-! # Combining two coarse observations of an arithmetic progression. -/

open Filter Finset

namespace E138

private abbrev PairCell (b : ℕ) := (Fin b → ℕ) × (Fin b → ℕ)

private def pairCell (b Q K R n : ℕ) : PairCell b :=
  (fun i ↦ Q * n / R^i.val % Q, fun i ↦ Q * K * n / R^i.val % Q)

private abbrev TemplateBound (k Q b : ℕ) := (k*Q*(2*k*k*Q+1))^b

private theorem two_templates (k Q b : ℕ) (hk : 0<k) (hQ : 0<Q) :
    ∃ T : Finset (Fin k → PairCell b), T.card ≤ (TemplateBound k Q b)^2 ∧
      ∀ a d K R, word k (pairCell b Q K R) a d ∈ T := by
  classical
  obtain ⟨W,hW,hmem⟩ := Erdos138.OrbitTemplates.quotient_templates k Q b hk hQ
  let glue (p : (Fin k → Fin b → ℕ) × (Fin k → Fin b → ℕ)) (t : Fin k) := (p.1 t,p.2 t)
  refine ⟨(W ×ˢ W).image glue, card_image_le.trans ?_, ?_⟩
  · rw [card_product,pow_two]; exact Nat.mul_le_mul hW hW
  · intro a d K R
    refine mem_image.mpr ⟨(_, _), mem_product.mpr ⟨hmem (Q*a) (Q*d) (fun i ↦ R^i.val),hmem (Q*K*a) (Q*K*d) (fun i ↦ R^i.val)⟩, ?_⟩
    funext t
    unfold glue word pairCell
    dsimp only
    rw [Nat.mul_add, Nat.mul_add]
    congr 1 <;> funext i <;> congr 2 <;> ring

private theorem good_step_inj {D Q K B k R d : ℕ} (hQ : 2*D+5 ≤ Q) (hR : 1<R)
    (h : ∃ i : Fin (B+1), Erdos138.Rotation.BigStep Q (2*D) k ((d:ℝ)/(R:ℝ)^i.val) ∨
      Erdos138.Rotation.BigStep Q (2*D) k ((K:ℝ)*d/(R:ℝ)^i.val)) :
    ∃ u>0, 2*(D*u) ≤ k ∧ ∀ a, Function.Injective (word D (pairCell (B+1) Q K R) a (u*d)) := by
  obtain ⟨i,hi|hi⟩ := h
  · obtain ⟨u,hu,hk,hz⟩ := hi
    refine ⟨u,hu,by simpa only [mul_comm u _, mul_assoc] using hk,fun a ↦ ?_⟩
    have hInj := grid_injective (a:=a) (T:=1) (R:=R^i.val) (d:=d) (u:=u) hQ (by positivity) (by simpa using hz)
    intro x y hxy
    apply hInj
    simpa [pairCell,word,mul_assoc] using congrFun (congrArg Prod.fst hxy) i
  · obtain ⟨u,hu,hk,hz⟩ := hi
    refine ⟨u,hu,by simpa only [mul_comm u _, mul_assoc] using hk,fun a ↦ ?_⟩
    have hInj := grid_injective (a:=a) (T:=K) (R:=R^i.val) (d:=d) (u:=u) hQ (by positivity) (by simpa using hz)
    intro x y hxy
    apply hInj
    simpa [pairCell,word,mul_assoc] using congrFun (congrArg Prod.snd hxy) i

theorem macro_theorem (B m : ℕ) (hm : 0 < m) :
    ∃ K : ℕ, 0<K ∧ ∃ C:ℕ, ∀ᶠ k:ℕ in atTop, ∀ R:ℕ, 1<R → ∃ b:ℕ→Bool, ∃ T : Finset (Fin k→Bool),
      T.card ≤ (k+1)^C ∧ (∀ a d, word k b a d ∈ T) ∧
        (∀ a d, Balanced (word k b a d) ∨ Near B m k K R d) := by
  classical
  obtain ⟨D,Q,hD,hQ,hQm,hs⟩ := macro_params (B+1) m hm
  have hQpos : 0<Q := by omega
  obtain ⟨W,hW,hWmem⟩ := two_templates D Q (B+1) hD hQpos
  have hsize : 2*(W.card:ℝ) ≤ 2*(((TemplateBound D Q (B+1))^2:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hW
  obtain ⟨mask, hmFair⟩ := exists_fair_injective W (hsize.trans_lt hs)
  obtain ⟨C,hC⟩ := macro_card_eventually Q (B+1)
  refine ⟨Q.factorial,Nat.factorial_pos _,C,?_⟩
  filter_upwards [hC,eventually_ge_atTop (4*D*Q.factorial)] with k hkc hk R hR
  have hkpos : 0<k := lt_of_lt_of_le (by positivity) hk
  let cell := pairCell (B+1) Q Q.factorial R
  let b := mask ∘ cell
  obtain ⟨L,hL,hLmem⟩ := two_templates k Q (B+1) hkpos hQpos
  refine ⟨b,L.image (fun w ↦ mask ∘ w),card_image_le.trans (hL.trans hkc),?_,?_⟩
  · intro a d; exact mem_image.mpr ⟨_, hLmem a d Q.factorial R, rfl⟩
  · intro a d
    rcases step_or_near (R:=R) (d:=d) hD hm hQm hk with hn|hs
    · exact Or.inr hn
    left
    obtain ⟨u,hu,hcost,hinj⟩ := good_step_inj hQ hR hs
    apply balanced_of_stride_blocks hD hu hcost (fun t ↦ b (a+t*d))
    intro v c _
    have h := hmFair _ (hWmem (a+v*d) (u*d) Q.factorial R) (hinj (a+v*d)) c
    simpa only [b,cell,Function.comp_apply,word,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using h

end E138
