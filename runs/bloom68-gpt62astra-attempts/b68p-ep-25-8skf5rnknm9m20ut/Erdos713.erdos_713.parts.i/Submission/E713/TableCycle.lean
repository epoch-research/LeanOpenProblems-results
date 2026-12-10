import Submission.E713.TableRecords

/-! # The four-cycle lower bound and internal record collisions -/
namespace E713.Table.Menu
open Finset SimpleGraph Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (M : Menu G)

lemma cycle_lb : ((M.count : ℝ)/size V^2)^4 ≤ av fun x ↦ bit (M.cycle x) := by
  let b x y := bit (M.amb x y)
  have sym (x y) : b x y = b y x := by exact congrArg bit (propext (M.amb_sym ..))
  let c (p : V × V) := av fun z ↦ b p.1 z * b p.2 z
  have hc : av c = av (fun z ↦ (av fun x ↦ b x z)^2) := by
    unfold c; rw [av_swap]; apply av_congr; intro z; rw [av_prod_mul (fun x ↦ b x z) (fun x ↦ b x z),sq]
  have den : (M.count : ℝ)/size V^2 = av (fun x ↦ av (b x)) := by
    rw [← av_prod (fun p : V × V ↦ bit (M.amb p.1 p.2)),av_set]; simp [count,size,sq]
  have h2 : ((M.count : ℝ)/size V^2)^2 ≤ av c := by rw [hc,den,av_swap b]; exact av_sq _
  apply le_trans (b := (av c)^2) (by rw [show 4 = 2*2 by decide,pow_mul]; gcongr : _)
  apply (av_sq _).trans_eq
  rw [av_four,av_prod]; apply av_congr; intro a
  have hcy (b' c' d : V) : M.cycle ![a,b',c',d] ↔ M.amb a b' ∧ M.amb b' c' ∧ M.amb c' d ∧ M.amb d a := by
    constructor
    · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
    · rintro ⟨h0,h1,h2,h3⟩ i; fin_cases i <;> assumption
  simp_rw [hcy,bit_and]; change av (fun c' ↦ (av fun z ↦ b a z * b c' z)^2) = av (fun b' ↦ av fun c' ↦ av fun d ↦ b a b' * (b b' c' * (b c' d * b d a)))
  rw [av_swap (fun b' c' ↦ _)]; apply av_congr; intro c'; rw [sq,← av_prod_mul,av_prod]; apply av_congr; intro b'; apply av_congr; intro d
  rw [sym b' c',sym d a]; ring

lemma sep_fails {B D : ℕ} (hB : ∀ a b, (M.out a b).card ≤ B) (hD : ∀ a, G.degree a ≤ D)
    (t : Fin 2) {u v : Slot} (hne : u ≠ v) :
    av (fun x ↦ bit (M.cycle x ∧ M.label t x u = M.label t x v)) ≤ (1+B+D)/size V := by
  let C : ℝ := 1+B+D
  have zero (p : States V → Prop) (h : ∀ x, ¬p x) : av (fun x ↦ bit (p x)) ≤ C/size V := by
    simp only [bit,if_neg (h _),av_const]; dsimp [C]; positivity
  have one : (1:ℝ) ≤ C := by dsimp [C]; linarith
  have state_entry (i j : Fin 4) (k : LocalSlot) :
      av (fun x ↦ bit (M.cycle x ∧ x i = M.label t x (.inr (j,k)))) ≤ C/size V := by
    by_cases hi : i = j ∨ i = j+1
    · apply zero; rintro x ⟨hc,he⟩; obtain ⟨hl,hr⟩ := M.entry_away (idx t j) (hc j) k
      rcases hi with rfl|rfl; exact hl he.symm; exact hr he.symm
    · apply fresh_coord i _ (fun x ↦ {M.label t x (.inr (j,k))})
      · intro; simpa using one
      · intro x y h; simp only [label]; rw [h j (by tauto),h (j+1) (by tauto)]
      · intro x h; simpa using h.2
  rcases u with i|⟨i,k⟩ <;> rcases v with j|⟨j,l⟩
  · apply fresh_coord i _ (fun x ↦ {x j})
    · intro; simpa using one
    · intro x y h; rw [h j (by rintro rfl; exact hne rfl)]
    · intro x h; simpa [label] using h.2
  · exact state_entry i j l
  · exact (av_mono fun x ↦ bit_mono (fun h ↦ ⟨h.1,h.2.symm⟩ : M.cycle x ∧ _ → M.cycle x ∧ x j = M.label t x (.inr (i,k)))).trans (state_entry j i k)
  · by_cases he : i = j
    · subst j; apply zero; rintro x ⟨hc,eq⟩; have := M.entry_inj (idx t i) (hc i) eq; exact hne (by rw [this])
    have fresh : ∀ i j : Fin 4, i ≠ j → ∃ a b, ((a=j ∧ b=j+1) ∨ (a=j+1 ∧ b=j)) ∧ a ≠ i ∧ a ≠ i+1 ∧ a ≠ b := by decide
    obtain ⟨a,b,hab,hi,hi',hb⟩ := fresh i j he
    apply fresh_coord a _ (fun x ↦ M.envelope (x b) (M.label t x (.inr (i,k))))
    · intro x; have hh := (card_union_le (M.out (x b) (M.label t x (.inr (i,k)))) (G.neighborFinset (M.label t x (.inr (i,k))))).trans
          (Nat.add_le_add (hB ..) (by simpa using hD (M.label t x (.inr (i,k)))))
      exact le_trans (by exact_mod_cast hh : _ ≤ (B:ℝ)+D) (by linarith)
    · intro x y h; simp only [label]; rw [h b hb.symm,h i hi.symm,h (i+1) hi'.symm]
    · rintro x ⟨hc,eq⟩; rw [eq]; obtain hh := M.entry_hit (idx t j) (hc j) l
      rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact hh.1; exact hh.2

lemma clean_lb {B D : ℕ} (hB : ∀ a b, (M.out a b).card ≤ B) (hD : ∀ a, G.degree a ≤ D) :
    ((M.count : ℝ)/size V^2)^4 ≤ av (fun x ↦ bit (M.clean x)) + 512*((1+B+D)/size V) := by
  let bad (t : Fin 2) (u v : Slot) (x : States V) := M.cycle x ∧ u ≠ v ∧ M.label t x u = M.label t x v
  have h (x) : bit (M.cycle x) ≤ bit (M.clean x) + ∑ t, ∑ u, ∑ v, bit (bad t u v x) := by
    calc _ ≤ bit (M.clean x ∨ ∃ t u v, bad t u v x) := bit_mono (by
           intro hc; by_cases hi : ∀ t, Function.Injective (M.label t x); exact Or.inl ⟨hc,hi⟩
           right; unfold Function.Injective at hi; push Not at hi; obtain ⟨t,u,v,he,hn⟩ := hi; exact ⟨t,u,v,hc,hn,he⟩)
         _ ≤ _ := (bit_or ..).trans (add_le_add_right ((bit_ex _).trans (sum_le_sum fun _ _ ↦ (bit_ex _).trans (sum_le_sum fun _ _ ↦ bit_ex _))) _)
  apply M.cycle_lb.trans ((av_mono h).trans _)
  simp only [av_add,av_sum]; apply add_le_add_right
  calc _ ≤ ∑ _t : Fin 2, ∑ _u : Slot, ∑ _v : Slot, (1+B+D)/size V := by
          apply sum_le_sum; intro t _; apply sum_le_sum; intro u _; apply sum_le_sum; intro v _; by_cases he : u = v
          · subst v; simp [bad,bit]; positivity
          · simpa [bad,he] using M.sep_fails hB hD t he
       _ = _ := by simp [Slot,LocalSlot,nsmul_eq_mul]; ring

end
end E713.Table.Menu
