import Submission.E713.ShadowRows

/-! # Counting internally separated four-state cycles -/
namespace E713.Shadow
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {r D : ℝ}
namespace Rows
variable (R : Rows G r)
abbrev States (V : Type*) := Fin 4 → V
abbrev Roots (V : Type*) := Fin 3 → V
abbrev Slot := Fin 4 ⊕ (Fin 4 × Fin 2)
def cycle (x : States V) := ∀ i, R.coupled (x i) (x (i+1))
def label (x : States V) : Slot → V
  | .inl i => x i
  | .inr (i,k) => R.wit (x i) (x (i+1)) k

def clean (x : States V) := R.cycle x ∧ Function.Injective (R.label x)

/-- Two finite Cauchy inequalities; these are homomorphisms, not embeddings. -/
lemma cycle_lb : R.density^4 ≤ av fun x ↦ bit (R.cycle x) := by
  let b x y := bit (R.coupled x y)
  have sym (x y) : b x y = b y x := by simp [b,coupled,and_comm]
  let c (p : V × V) := av fun z ↦ b p.1 z * b p.2 z
  have hc : av c = av (fun z ↦ (av fun x ↦ b x z)^2) := by
    unfold c; rw [av_swap]; apply av_congr; intro z; rw [av_prod_mul (fun x ↦ b x z) (fun x ↦ b x z),sq]
  have h2 : R.density^2 ≤ av c := by rw [hc]; simpa only [density,av_swap (fun x y ↦ bit (R.coupled x y)),b] using av_sq (fun z ↦ av fun x ↦ b x z)
  have hc4 : R.density^4 ≤ av fun p ↦ c p ^ 2 := (by nlinarith only [sq_nonneg R.density,sq_nonneg (av c - R.density^2),mul_nonneg (sq_nonneg R.density) (sub_nonneg.mpr h2)] : R.density^4 ≤ (av c)^2) |>.trans (av_sq _)
  apply hc4.trans_eq
  rw [av_four,av_prod]; apply av_congr; intro a
  have hcy (b' c' d : V) : R.cycle ![a,b',c',d] ↔ R.coupled a b' ∧ R.coupled b' c' ∧ R.coupled c' d ∧ R.coupled d a := by
    constructor
    · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
    · rintro ⟨h0,h1,h2,h3⟩ i; fin_cases i <;> assumption
  simp_rw [hcy,bit_and]; change av (fun c' ↦ (av fun z ↦ b a z * b c' z)^2) = av (fun b' ↦ av fun c' ↦ av fun d ↦ b a b' * (b b' c' * (b c' d * b d a)))
  rw [av_swap (fun b' c' ↦ _)]; apply av_congr; intro c'; rw [sq,← av_prod_mul,av_prod]; apply av_congr; intro b'; apply av_congr; intro d
  rw [sym b' c',sym d a]; ring

lemma sep_fails {u u' : Slot} (hne : u ≠ u') (hD : ∀ x, (G.degree x : ℝ) ≤ D) :
    av (fun x ↦ bit (R.cycle x ∧ R.label x u = R.label x u')) ≤ (1+D)/size V := by
  have d0 := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have sw (i : Fin 4) (k : Fin 4 × Fin 2) :
      av (fun x ↦ bit (R.cycle x ∧ x i = R.label x (.inr k))) ≤ (1+D)/size V := by
    by_cases he : i = k.1 ∨ i = k.1+1
    · apply (av_bound (a := 0) _).trans (by positivity)
      intro x; have hn : ¬ (R.cycle x ∧ x i = R.label x (.inr k)) := by
        rintro ⟨hc,h⟩; have ha := (hc k.1).1
        rcases he with he|he <;> rw [he] at h
        · exact (R.left _ _ ha k.2).ne h.symm
        · exact (R.right _ _ _ ha k.2).ne h.symm
      simp [bit,hn]
    · apply fresh_coord i _ (fun x ↦ {R.label x (.inr k)})
      · intro x; simp; linarith
      · intro x y h; rcases k with ⟨j,l⟩; change {R.wit _ _ l} = {R.wit _ _ l}; rw [h j (by tauto),h (j+1) (by tauto)]
      · intro x h; simpa using h.2
  rcases u with i|⟨j,k⟩ <;> rcases u' with i'|⟨j',k'⟩
  · apply fresh_coord i _ (fun x ↦ {x i'})
    · intro x; simp; linarith
    · intro x y h; rw [h i' (by rintro rfl; exact hne rfl)]
    · intro x h; simpa [label] using h.2
  · exact sw i (j',k')
  · apply (av_mono (fun x ↦ bit_mono (fun h ↦ ⟨h.1,h.2.symm⟩ : R.cycle x ∧ _ → R.cycle x ∧ x i' = R.label x (.inr (j,k))))).trans (sw i' (j,k))
  · by_cases hj : j = j'
    · subst j'; apply (av_bound (a := 0) _).trans (by positivity)
      intro x; have hn : ¬ (R.cycle x ∧ R.label x (.inr (j,k)) = R.label x (.inr (j,k'))) := by
        rintro ⟨hc,h⟩; have he : k = k' := R.sep _ _ (hc j).1 h; exact hne (by rw [he])
      simp [bit,hn]
    · have new_end : ∀ j j' : Fin 4, j ≠ j' → ∃ l, (l = j' ∨ l = j'+1) ∧ l ≠ j ∧ l ≠ j+1 := by decide
      obtain ⟨l,hl,hlj,hln⟩ := new_end _ _ hj
      apply fresh_coord l _ (fun x ↦ G.neighborFinset (R.label x (.inr (j,k))))
      · intro x; rw [card_neighborFinset_eq_degree]; linarith [hD (R.label x (.inr (j,k)))]
      · intro x y h; apply congrArg (fun z ↦ G.neighborFinset z); simp only [label]; rw [h j hlj.symm,h (j+1) hln.symm]
      · rintro x ⟨hc,he⟩; rw [he]; apply (G.mem_neighborFinset ..).mpr; have ha := (hc j').1
        rcases hl with rfl|rfl
        · exact R.left _ _ ha _
        · exact R.right _ _ _ ha _

lemma clean_lb (hD : ∀ x, (G.degree x : ℝ) ≤ D) :
    R.density^4 ≤ av (fun x ↦ bit (R.clean x)) + 144*((1+D)/size V) := by
  let bad (u v : Slot) (x : States V) := R.cycle x ∧ u ≠ v ∧ R.label x u = R.label x v
  have h (x) : bit (R.cycle x) ≤ bit (R.clean x) + ∑ u, ∑ v, bit (bad u v x) := by
    calc _ ≤ bit (R.clean x ∨ ∃ u v, bad u v x) := bit_mono (by intro hc; by_cases hi : Function.Injective (R.label x); exact Or.inl ⟨hc,hi⟩; right; unfold Function.Injective at hi; push Not at hi; obtain ⟨i,j,hij,hne⟩ := hi; exact ⟨i,j,hc,hne,hij⟩)
         _ ≤ _ := (bit_or ..).trans (add_le_add_right ((bit_ex _).trans (sum_le_sum fun _ _ ↦ bit_ex _)) _)
  apply R.cycle_lb.trans ((av_mono h).trans _)
  simp only [av_add,av_sum]; apply add_le_add_right
  calc _ ≤ ∑ _u : Slot, ∑ _v : Slot, (1+D)/size V := by
          apply sum_le_sum; intro u _; apply sum_le_sum; intro v _; by_cases he : u = v
          · subst v; simp [bad,bit]; have hd := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V)); positivity
          · simpa [bad,he] using R.sep_fails he hD
       _ = _ := by simp [Slot,nsmul_eq_mul]; ring

end Rows
end
end E713.Shadow
