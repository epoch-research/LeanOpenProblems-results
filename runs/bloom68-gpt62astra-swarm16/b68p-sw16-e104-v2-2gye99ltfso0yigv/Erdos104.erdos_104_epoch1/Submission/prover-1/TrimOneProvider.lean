import Submission.TrimOneActual

/-! TrimOneProvider. -/

open Finset
open scoped ComplexConjugate
attribute [local instance low] Classical.propDecidable
noncomputable section
namespace Erdos104.TrimOneProvider
open F96OrdinaryWall F96SupportLift TrimOneActual TrimOneSigns

def Ordinary (a b c q : ℂ) : Prop := (a≠b ∧ a≠c ∧ b≠c) ∧
  dist q a=1 ∧ dist q b=1 ∧ dist q c=1

def One (m C h : ℕ) : Prop := ∀ F : {F : Poly // F ≠ 0 ∧ F.totalDegree ≤ m},
  ∀ (Q : Finset ℂ) (a b c : Q → ℂ) (n j : ℕ), 0<j → C*(j+1)^h ≤ n →
  (univ.image a).card ≤ n → (univ.image b).card ≤ n → (univ.image c).card ≤ n →
  (∀ q, Ordinary (a q) (b q) (c q) q.val) →
  (∀ q, a q ∈ (Set.univ : Set ℂ) ∧ value F.val (b q) = 0 ∧ c q ∈ (Set.univ : Set ℂ)) → j*Q.card≤n^2

private theorem bars {a b c q : ℂ} (h : rawTrue a b c q) : Ordinary a b c q := by
  have hd (z : ℂ) (hz : (q-z)*(conj q-conj z)=1) : dist q z=1 := by
    rw [←map_sub,Complex.mul_conj,←Complex.ofReal_one,Complex.ofReal_inj,Complex.normSq_eq_norm_sq] at hz
    rw [dist_eq_norm]; nlinarith only [hz,norm_nonneg (q-z)]
  refine ⟨?_,hd _ h.1.1,hd _ h.1.2,hd _ h.2.1⟩
  have ht := h.2.2; refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> (apply ht; ring)

theorem bill (one : ∀ m, ∃ C h, One m C h) : OneBill := by
  intro m j hj; obtain ⟨C,h,hC⟩ := one m
  refine ⟨C*(j+1)^h,?_⟩; intro ι E a b c q n hn ha hb hc hi he F hf hdeg
  let T := E.filter fun e => value F (b e) = 0
  let Q := T.image q
  let f (p : Q) : ι := (mem_image.mp p.property).choose
  have h (p : Q) : f p ∈ T ∧ q (f p) = p.val := (mem_image.mp p.property).choose_spec
  have inc (p : Q) := (mem_filter.mp (h p).1).1
  have cap (x : ι → ℂ) : (univ.image (x ∘ f)).card ≤ (E.image x).card := by
    apply card_le_card; rintro _ hz; obtain ⟨p,_,rfl⟩ := mem_image.mp hz; exact mem_image_of_mem x (inc p)
  have count : j*Q.card ≤ n^2 := hC ⟨F,hf,hdeg⟩ Q (a ∘ f) (b ∘ f) (c ∘ f) n j hj hn
    ((cap a).trans ha) ((cap b).trans hb) ((cap c).trans hc)
    (fun p => (h p).2 ▸ bars (he (f p) (inc p)))
    (fun p => ⟨Set.mem_univ _,(mem_filter.mp (h p).1).2,Set.mem_univ _⟩)
  rwa [show Q.card = T.card from card_image_of_injOn (hi.mono (filter_subset ..))] at count

theorem actualTrimOfOne (one : ∀ m, ∃ C h, One m C h) : RawTrim := rawTrim (bill one)

end Erdos104.TrimOneProvider
