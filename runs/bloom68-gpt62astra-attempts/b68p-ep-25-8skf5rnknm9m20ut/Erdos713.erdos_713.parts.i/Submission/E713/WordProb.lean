import Submission.E713.ShadowAverage

/-! # Counting bad events under the original uniform product law -/

namespace E713.Word
open Finset Shadow
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def prob (P : X → Prop) := av fun x ↦ bit (P x)

lemma prob_hits (P : X → Prop) : prob P = (Round.hits P : ℝ) / size X := by
  classical
  simp [prob, av, bit, Round.hits]

lemma prob_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q :=
  av_mono fun x ↦ bit_mono (h x)

lemma prob_congr {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) : prob P = prob Q :=
  av_congr fun x ↦ congrArg bit (propext (h x))

@[simp] lemma prob_false : prob (fun _ : X ↦ False) = 0 := by simp [prob,av,bit]

lemma prob_or (P Q : X → Prop) : prob (fun x ↦ P x ∨ Q x) ≤ prob P + prob Q :=
  (av_mono fun _ ↦ bit_or ..).trans_eq (av_add ..)

lemma prob_exists (P : Y → X → Prop) : prob (fun x ↦ ∃ y, P y x) ≤ ∑ y, prob (P y) :=
  (av_mono fun x ↦ bit_ex (fun y ↦ P y x)).trans_eq (av_sum ..)

lemma prob_cover {P : X → Prop} (Q : Y → X → Prop) {c : ℝ}
    (h : ∀ x, P x → ∃ i, Q i x) (cap : ∀ i, prob (Q i) ≤ c) : prob P ≤ size Y * c := by
  apply (prob_mono h).trans ((prob_exists Q).trans _)
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ ↦ cap i

lemma prob_equiv (e : X ≃ Y) (P : Y → Prop) : prob (fun x ↦ P (e x)) = prob P := av_equiv e (fun y ↦ bit (P y))

lemma prob_prod (P : X × Y → Prop) : prob P = av (fun x ↦ prob fun y ↦ P (x,y)) := av_prod ..

/-- Compare counts by a map which need only be injective on the source event. -/
lemma hits_injOn {P : X → Prop} {Q : Y → Prop} (f : X → Y) (h : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y) : Round.hits P ≤ Round.hits Q := by
  classical
  rw [Round.hits_eq_card, Round.hits_eq_card]
  exact Fintype.card_le_of_injective (fun x ↦ ⟨f x.val, h x.val x.property⟩)
    (fun x y he ↦ Subtype.ext (inj _ _ x.property y.property (congrArg Subtype.val he)))

end
end E713.Word
