import Submission.LocalQuad

/-! # Long-row goodness of a sparse correcting table

A bounded integer quadratic word of length at least three is determined by three
initial values. Its leading coefficient is nonzero, so at least half the words'
positions are distinct. The chance that one fixed word remains monochromatic
is exponentially small, even when its prescribed baseline is arbitrary.
-/

open scoped Classical BigOperators
open Finset

namespace Erdos138.LocalJ

private def quadratic {H n : ℕ} (v : Fin n → Fin (H+1)) : Prop :=
  ∃ A B E : ℤ, E ≠ 0 ∧ ∀ i : Fin n,
    ((v i).val : ℤ) = A + B * (i.val : ℤ) + E * (i.val : ℤ)^2

def GoodJ (H n : ℕ) {M : ℕ} (g : Fin (H+1) → Bool) (J : Fin (H+1) → Fin M) : Prop :=
  ∀ (v : Fin n → Fin (H+1)) (A B E : ℤ), E ≠ 0 →
    (∀ i : Fin n, ((v i).val : ℤ) = A + B*(i.val:ℤ) + E*(i.val:ℤ)^2) →
      ∀ c : Bool, ∃ i : Fin n, xor (g (v i)) (decide ((J (v i)).val = 0)) ≠ c

private theorem half_range {H n : ℕ} {v : Fin n → Fin (H+1)} (h : quadratic v) :
    n ≤ 2 * (univ.image v).card := by
  obtain ⟨A,B,E,hE,hv⟩ := h
  have hinj : Set.InjOn (fun t : Fin n => (t.val : ℤ)) (univ : Finset (Fin n)) := by
    intro a _ b _ hab
    apply Fin.ext
    change (a.val : ℤ) = (b.val : ℤ) at hab
    exact_mod_cast hab
  have hz := LocalQuad.half_image (univ : Finset (Fin n)) (fun t => (t.val : ℤ)) hinj A B E hE
  change _ ≤ 2 * (univ.image (fun i : Fin n => A + B * i.val + E * (i.val : ℤ)^2)).card at hz
  simp only [card_univ, Fintype.card_fin, ← hv] at hz
  have he : univ.image (fun i : Fin n => ((v i).val : ℤ)) = (univ.image v).image (fun x : Fin (H+1) => (x.val : ℤ)) := by rw [image_image]; rfl
  rw [he] at hz
  exact hz.trans (Nat.mul_le_mul_left _ card_image_le)

private theorem quad_count {H n : ℕ} (hn : 3 ≤ n) :
    (univ.filter (fun v : Fin n → Fin (H+1) => quadratic v)).card ≤ (H+1)^3 := by
  let S := univ.filter (fun v : Fin n → Fin (H+1) => quadratic v)
  let key (v : Fin n → Fin (H+1)) : Fin (H+1) × Fin (H+1) × Fin (H+1) :=
    (v ⟨0,by omega⟩,v ⟨1,by omega⟩,v ⟨2,by omega⟩)
  have hi : Set.InjOn key (S : Set _) := by
    intro v hV w hW hkey
    obtain ⟨A,B,E,_,hv⟩ := (mem_filter.mp hV).2
    obtain ⟨A',B',E',_,hw⟩ := (mem_filter.mp hW).2
    obtain ⟨h0,h1,h2⟩ : v ⟨0,by omega⟩ = w ⟨0,by omega⟩ ∧ v ⟨1,by omega⟩ = w ⟨1,by omega⟩ ∧ v ⟨2,by omega⟩ = w ⟨2,by omega⟩ := by simpa [key] using hkey
    have eqn (i : Fin n) (h : v i = w i) : A + B*(i.val:ℤ) + E*(i.val:ℤ)^2 = A' + B'*(i.val:ℤ) + E'*(i.val:ℤ)^2 := by rw [← hv, h, hw]
    have hA := eqn _ h0
    have hB := eqn _ h1
    have hE := eqn _ h2
    norm_num at hA hB hE
    have he : E = E' := by omega
    have hb : B = B' := by omega
    funext i
    apply Fin.ext
    have : ((v i).val:ℤ) = ((w i).val:ℤ) := by rw [hv, hw, hA, hb, he]
    exact_mod_cast this
  calc
    _ = (S.image key).card := (card_image_of_injOn hi).symm
    _ ≤ Fintype.card (Fin (H+1) × Fin (H+1) × Fin (H+1)) := card_le_univ _
    _ = _ := by simp; ring

private theorem prob_mono_word {H n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M)
    {v : Fin n → Fin (H+1)} (hv : quadratic v) (g : Fin (H+1) → Bool) (c : Bool) :
    QLocal.prob (fun J : Fin (H+1) → Fin M => ∀ i : Fin n,
      xor (g (v i)) (decide ((J (v i)).val = 0)) = c) ≤
        Real.exp (-(n : ℝ)/(8*(M:ℝ))) := by
  let s := univ.image v
  let P (x : Fin (H+1)) (a : Fin M) := xor (g x) (decide (a.val = 0)) ≠ c
  have hP (x) (_ : x ∈ s) : ∃ a, P x a := by
    cases h : g x <;> cases c
    · exact ⟨⟨0, by omega⟩, by simp [P,h]⟩
    · exact ⟨⟨1, by omega⟩, by simp [P,h]⟩
    · exact ⟨⟨1, by omega⟩, by simp [P,h]⟩
    · exact ⟨⟨0, by omega⟩, by simp [P,h]⟩
  have hhalf := half_range hv
  have hspos : 0 < s.card := by dsimp [s]; omega
  apply (QLocal.prob_mono _).trans ((QLocal.prob_lower_tail (L := M) (by omega) s P hP).trans (Real.exp_le_exp.mpr _))
  · intro J hj
    have hempty : s.filter (fun i => P i (J i)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, hp⟩ := mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hp (hj i)
    rw [hempty]; simp only [card_empty, Nat.cast_zero]
    positivity
  · have hh : (n : ℝ) ≤ 2*(s.card : ℝ) := by exact_mod_cast hhalf
    have hm : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    field_simp
    linarith

theorem prob_not_goodJ {H n M : ℕ} (hn : 3 ≤ n) (hM : 2 ≤ M) (g : Fin (H+1) → Bool) :
    QLocal.prob (fun J : Fin (H+1) → Fin M => ¬GoodJ H n g J) ≤
      2 * ((H+1:ℕ):ℝ)^3 * Real.exp (-(n:ℝ)/(8*(M:ℝ))) := by
  let S := univ.filter (fun v : Fin n → Fin (H+1) => quadratic v)
  let P (p : (Fin n → Fin (H+1)) × Bool) (J : Fin (H+1) → Fin M) := ∀ i : Fin n,
    xor (g (p.1 i)) (decide ((J (p.1 i)).val = 0)) = p.2
  apply (QLocal.prob_mono (Q := fun J => ∃ p ∈ S ×ˢ (univ : Finset Bool), P p J) _).trans
    ((QLocal.prob_bounded_exists _ P).trans _)
  · intro J hj
    unfold GoodJ at hj
    push Not at hj
    obtain ⟨v,A,B,E,he,hv,c,hc⟩ := hj
    exact ⟨(v,c), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨A,B,E,he,hv⟩⟩, mem_univ _⟩,hc⟩
  · set b := Real.exp (-(n:ℝ)/(8*(M:ℝ)))
    calc
      _ ≤ ∑ _p ∈ S ×ˢ (univ : Finset Bool), b := by
        apply sum_le_sum
        rintro ⟨v,c⟩ hp
        exact prob_mono_word (by omega) hM (mem_filter.mp (mem_product.mp hp).1).2 g c
      _ = ((S.card : ℝ) * 2) * b := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have hc : (S.card : ℝ) ≤ ((H+1:ℕ):ℝ)^3 := by exact_mod_cast quad_count (H := H) hn
        linarith

end Erdos138.LocalJ
