import Submission.E713.ShadowCycle

/-! # Three shared root choices on an internally clean cycle -/
namespace E713.Shadow.Rows
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {r : ℝ} (R : Rows G r)

def labels (x : States V) := univ.image (R.label x)
lemma labels_card (x : States V) : (R.labels x).card ≤ 12 := card_image_le.trans (by simp [Slot])
lemma label_mem (x : States V) (u : Slot) : R.label x u ∈ R.labels x := mem_image_of_mem _ (mem_univ _)

structure Good (h : Roots V) (x : States V) : Prop where
  state : R.clean x
  live : ∀ i : Fin 3, h i ∈ R.bag (x i.castSucc) (x i.succ)
  inj : Function.Injective h
  away : ∀ i, h i ∉ R.labels x

def weight (h : Roots V) (x : States V) := R.K (h 0) (x 0) (x 1) * R.K (h 1) (x 1) (x 2) * R.K (h 2) (x 2) (x 3)
lemma weight_nn (h : Roots V) (x : States V) : 0 ≤ R.weight h x := mul_nonneg (mul_nonneg (R.K_nn ..) (R.K_nn ..)) (R.K_nn ..)
def goodMass (h : Roots V) := av fun x ↦ R.weight h x * bit (R.Good h x)

private lemma integrate_three (f : V → ℝ) (g : V → V → ℝ) (k : V → V → V → ℝ)
    (fnn : ∀ a, 0 ≤ f a) (gnn : ∀ a b, 0 ≤ g a b)
    (hf : 1/2 ≤ av f) (hg : ∀ a, 1/2 ≤ av (g a)) (hk : ∀ a b, 1/2 ≤ av (k a b)) :
    1/8 ≤ av (fun a ↦ av fun b ↦ av fun c ↦ f a * g a b * k a b c) := by
  simp only [av_cmul]
  calc (1:ℝ)/8 ≤ av f * ((1/2)*(1/2)) := by linarith
       _ = av (fun a ↦ f a * ((1/2)*(1/2))) := (av_mul ..).symm
       _ ≤ _ := by
         apply av_mono; intro a
         calc _ ≤ f a * (av (g a) * (1/2)) := by exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg a) (by norm_num)) (fnn a)
              _ = av (fun b ↦ f a * g a b * (1/2)) := by simp only [av_mul,av_cmul]; ring
              _ ≤ _ := av_mono fun b ↦ mul_le_mul_of_nonneg_left (hk ..) (mul_nonneg (fnn _) (gnn ..))

private lemma roots_lb (hr : 30 ≤ r) (x : States V) (cx : R.clean x) :
    1/8 ≤ av (fun h ↦ R.weight h x * bit (R.Good h x)) := by
  let F (i : Fin 3) (s : Finset V) (h : V) := R.K h (x i.castSucc) (x i.succ) * bit (h ∉ s)
  let S := R.labels x
  have f0 (i s h) : 0 ≤ F i s h := mul_nonneg (R.K_nn ..) (bit_nn _)
  have fb (i : Fin 3) (s : Finset V) (hs : s.card ≤ 15) : 1/2 ≤ av (F i s) := by
    apply R.fresh_mass
    · have hh := (cx.1 i.castSucc).1; fin_cases i <;> exact hh
    · have hs' : (s.card : ℝ) ≤ 15 := by exact_mod_cast hs
      linarith
  have hs := R.labels_card x
  have hs₁ (a : V) : (insert a S).card ≤ 13 := (card_insert_le ..).trans (by change (R.labels x).card+1 ≤ 13; omega)
  have hs₂ (a b : V) : (insert b (insert a S)).card ≤ 14 := (card_insert_le ..).trans (by have := hs₁ a; omega)
  rw [av_three]; apply (integrate_three (F 0 S) (fun a ↦ F 1 (insert a S)) (fun a b ↦ F 2 (insert b (insert a S)))
    (f0 0 S) (fun a ↦ f0 1 (insert a S)) (fb _ _ (by exact hs.trans (by decide))) (fun a ↦ fb _ _ ((hs₁ a).trans (by decide)))
    (fun a b ↦ fb _ _ ((hs₂ a b).trans (by decide)))).trans
  apply av_mono; intro a; apply av_mono; intro b; apply av_mono; intro c
  let h : Roots V := ![a,b,c]
  change F 0 S a * F 1 (insert a S) b * F 2 (insert b (insert a S)) c ≤ R.weight h x * bit (R.Good h x)
  have fn (i s v) (hn : F i s v ≠ 0) : v ∈ R.bag (x i.castSucc) (x i.succ) ∧ v ∉ s := by
    dsimp only [F,K,bit] at hn; split_ifs at hn <;> simp_all
  by_cases hz : F 0 S a * F 1 (insert a S) b * F 2 (insert b (insert a S)) c = 0
  · rw [hz]; exact mul_nonneg (R.weight_nn ..) (bit_nn _)
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  obtain ⟨a₁,a₂⟩ := fn _ _ _ ha; obtain ⟨b₁,b₂⟩ := fn _ _ _ hb; obtain ⟨c₁,c₂⟩ := fn _ _ _ hc
  have hgood : R.Good h x := by
    simp only [mem_insert,not_or] at b₂ c₂
    refine ⟨cx,?_,?_,?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i j he; fin_cases i <;> fin_cases j <;> first | rfl | exact (b₂.1 he).elim | exact (b₂.1 he.symm).elim | exact (c₂.1 he).elim | exact (c₂.1 he.symm).elim | exact (c₂.2.1 he).elim | exact (c₂.2.1 he.symm).elim
    · intro i; fin_cases i <;> first | exact a₂ | exact b₂.2 | exact c₂.2.2
  simp only [F,bit,if_pos hgood,if_pos a₂,if_pos b₂,if_pos c₂,mul_one]; rfl

theorem mass_lb (hr : 30 ≤ r) {D : ℝ} (hD : ∀ x, (G.degree x : ℝ) ≤ D) :
    R.density^4 ≤ 8 * av R.goodMass + 144*((1+D)/size V) := by
  apply (R.clean_lb hD).trans; apply add_le_add_left
  unfold goodMass; rw [av_swap,← av_cmul]; apply av_mono; intro x
  by_cases cx : R.clean x
  · have hl := R.roots_lb hr x cx; rw [show bit (R.clean x) = 1 by simp [bit,cx]]; linarith only [hl]
  · simp only [bit,if_neg cx]; apply mul_nonneg (by norm_num); exact av_nn fun h ↦ mul_nonneg (R.weight_nn ..) (bit_nn _)

end
end E713.Shadow.Rows
