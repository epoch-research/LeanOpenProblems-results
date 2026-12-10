import FormalConjecturesUtil

/-! # From local codegree budgets to nearly-full Hamming balls -/

namespace Erdos713.NearMoments

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V]

noncomputable abbrev codeg (N : V → Finset V) (a b : V) : ℕ := (N a ∩ N b).card

noncomputable def ham (N : V → Finset V) (a b : V) : ℕ :=
  (N a \ N b).card + (N b \ N a).card

lemma codeg_comm (N : V → Finset V) (a b : V) : codeg N a b = codeg N b a := by
  simp only [codeg, inter_comm]

lemma codeg_le (N : V → Finset V) (a b : V) : codeg N a b ≤ (N a).card :=
  card_le_card inter_subset_left

lemma ham_add_two_codeg (N : V → Finset V) (a b : V) :
    ham N a b + 2 * codeg N a b = (N a).card + (N b).card := by
  classical
  have h₁ := card_sdiff_add_card_inter (N a) (N b)
  have h₂ := card_sdiff_add_card_inter (N b) (N a)
  rw [inter_comm (N b)] at h₂
  dsimp [ham, codeg]
  omega

lemma card_le_ham_add_codeg (N : V → Finset V) (a b : V) :
    (N a).card ≤ ham N a b + codeg N a b := by
  classical
  dsimp [ham, codeg]
  have := card_sdiff_add_card_inter (N a) (N b)
  omega

noncomputable def above (N : V → Finset V) (k : ℕ) (A : Finset V) : Finset (V × V) :=
  (A ×ˢ A).filter (fun p ↦ k < codeg N p.1 p.2)

@[simp] theorem mem_above (N : V → Finset V) (k : ℕ) (A : Finset V) (p : V × V) :
    p ∈ above N k A ↔ (p.1 ∈ A ∧ p.2 ∈ A) ∧ k < codeg N p.1 p.2 := by
  simp [above]

section Rows

variable {N : V → Finset V} (hs : ∀ x y, y ∈ N x ↔ x ∈ N y)
include hs

theorem lamp_first (T : Finset V) (a : V) :
    ∑ b ∈ T, codeg N a b = ∑ x ∈ N a, (T ∩ N x).card := by
  classical
  calc _ = ∑ b ∈ T, ∑ _x ∈ N a ∩ N b, 1 := by simp [codeg]
       _ = ∑ x ∈ N a, ∑ _b ∈ T ∩ N x, 1 := by
            apply sum_comm'
            intro b x
            simp only [mem_inter, hs b x]
            tauto
       _ = _ := by simp

theorem lamp_second (T : Finset V) (a : V) :
    ∑ b ∈ T, (codeg N a b)^2 =
      ∑ p ∈ N a ×ˢ N a, (T ∩ (N p.1 ∩ N p.2)).card := by
  classical
  calc _ = ∑ b ∈ T, ∑ _p ∈ (N a ∩ N b) ×ˢ (N a ∩ N b), 1 := by simp [codeg, sq]
       _ = ∑ p ∈ N a ×ˢ N a, ∑ _b ∈ T ∩ (N p.1 ∩ N p.2), 1 := by
            apply sum_comm'
            intro b p
            simp only [mem_inter, mem_product, hs b p.1, hs b p.2]
            tauto
       _ = _ := by simp

theorem wedge_sum {R : Type*} [AddCommMonoid R] (w : V × V → R) :
    ∑ a, ∑ p ∈ N a ×ˢ N a, w p = ∑ p : V × V, codeg N p.1 p.2 • w p := by
  classical
  calc _ = ∑ p : V × V, ∑ _a ∈ N p.1 ∩ N p.2, w p := by
            apply sum_comm'
            intro a p
            simp only [mem_inter, mem_product, mem_univ, true_and, and_true, hs a p.1, hs a p.2]
       _ = _ := by simp [codeg]

theorem sum_sq_degree_eq : ∑ a, (N a).card^2 = ∑ p : V × V, codeg N p.1 p.2 := by
  simpa [sq] using wedge_sum hs (fun _ ↦ (1 : ℕ))

theorem sum_above_eq (k : ℕ) :
    ∑ a, (above N k (N a)).card = ∑ p ∈ above N k univ, codeg N p.1 p.2 := by
  classical
  calc _ = ∑ a, ∑ p ∈ N a ×ˢ N a, if k < codeg N p.1 p.2 then (1 : ℕ) else 0 := by
            simp only [above, card_filter]
       _ = _ := (wedge_sum hs _).trans <| by
            simp only [above, nsmul_eq_mul, mul_ite, mul_one, mul_zero, univ_product_univ, sum_filter, Nat.cast_id]

end Rows

theorem atoms_bound (N : V → Finset V) (k : ℕ) (T A : Finset V) :
    (A.filter (fun x ↦ k < (T ∩ N x).card)).card ≤
      Nat.sqrt (above N k A).card * 2^T.card := by
  classical
  let g (x : V) := T ∩ N x
  let F := A.filter (fun x ↦ k < (g x).card)
  change F.card ≤ _
  rw [← card_powerset]
  apply card_le_mul_card_image_of_maps_to (f := g)
  · intro x _; exact mem_powerset.mpr inter_subset_left
  · intro U _
    apply Nat.le_sqrt.mpr
    let S := F.filter (fun x ↦ g x = U)
    calc S.card * S.card = (S ×ˢ S).card := (card_product _ _).symm
         _ ≤ _ := by
           apply card_le_card
           intro p hp
           obtain ⟨hx,hy⟩ := mem_product.mp hp
           obtain ⟨hf,he⟩ := mem_filter.mp hx
           obtain ⟨hf',he'⟩ := mem_filter.mp hy
           obtain ⟨hA,hk⟩ := mem_filter.mp hf
           refine (mem_above ..).mpr ⟨⟨hA, (mem_filter.mp hf').1⟩, hk.trans_le (card_le_card ?_)⟩
           intro z hz
           refine mem_inter.mpr ⟨(mem_inter.mp hz).2,?_⟩
           have hz' : z ∈ g p.2 := (he.trans he'.symm) ▸ hz
           exact (mem_inter.mp hz').2

theorem lamp_first_le {N : V → Finset V} (hs : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (k : ℕ) (T : Finset V) (a : V) :
    ∑ b ∈ T, codeg N a b ≤ k * (N a).card +
      (T.card * 2^T.card) * Nat.sqrt (above N k (N a)).card := by
  classical
  rw [lamp_first hs]
  let U (x : V) := T ∩ N x
  calc _ ≤ ∑ x ∈ N a, (k + (if k < (U x).card then 1 else 0) * T.card) := by
            apply sum_le_sum
            intro x _
            change (U x).card ≤ _
            split_ifs with h
            · have hle : (U x).card ≤ T.card := card_le_card inter_subset_left
              omega
            · omega
       _ = k * (N a).card + (N a |>.filter (fun x ↦ k < (U x).card)).card * T.card := by
            rw [sum_add_distrib, ← sum_mul, sum_boole]; simp [mul_comm]
       _ ≤ _ := by
            have hu := Nat.mul_le_mul_right T.card (atoms_bound N k T (N a))
            dsimp [U]
            nlinarith only [hu]

theorem macro_card_le {N : V → Finset V} (hs : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (k l : ℕ) (T : Finset V) (a : V) (hT : ∀ b ∈ T, l ≤ codeg N a b) :
    T.card * l^2 ≤ k * (N a).card^2 + T.card * (above N k (N a)).card := by
  classical
  calc _ = ∑ _b ∈ T, l^2 := by simp
       _ ≤ ∑ b ∈ T, (codeg N a b)^2 := sum_le_sum (fun b hb ↦ Nat.pow_le_pow_left (hT b hb) 2)
       _ = _ := lamp_second hs T a
       _ ≤ ∑ p ∈ N a ×ˢ N a, (k + (if k < codeg N p.1 p.2 then 1 else 0) * T.card) := by
            apply sum_le_sum
            intro p _
            split_ifs with h
            · have := card_le_card (inter_subset_left (s₁ := T) (s₂ := N p.1 ∩ N p.2))
              omega
            · have := card_le_card (inter_subset_right (s₁ := T) (s₂ := N p.1 ∩ N p.2))
              dsimp [codeg] at *
              omega
       _ = _  := by
            rw [sum_add_distrib, ← sum_mul, sum_boole]; simp [above, sq, mul_comm, mul_left_comm]

noncomputable def residual (N : V → Finset V) (T : Finset V) (L : ℕ) (a : V) : ℕ :=
  ((N a ×ˢ N a).filter (fun p ↦ L < ((N p.1 ∩ N p.2) \ T).card)).card

theorem lamp_second_deficit_le {N : V → Finset V} (hs : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (T : Finset V) (t L : ℕ) (a : V) :
    t * (N a).card^2 - (∑ b ∈ T, (codeg N a b)^2) ≤
      (∑ p ∈ N a ×ˢ N a, (t - codeg N p.1 p.2)) + L * (N a).card^2 +
      t * residual N T L a := by
  classical
  rw [lamp_second hs]
  apply Nat.sub_le_of_le_add
  calc t * (N a).card^2 = ∑ _p ∈ N a ×ˢ N a, t := by simp [sq, mul_comm, mul_left_comm]
       _ ≤ ∑ p ∈ N a ×ˢ N a, (((t - codeg N p.1 p.2) + L +
          t * (if L < ((N p.1 ∩ N p.2) \ T).card then 1 else 0)) +
          (T ∩ (N p.1 ∩ N p.2)).card) := by
            apply sum_le_sum
            intro p _
            split_ifs with h
            · omega
            · dsimp [codeg]
              have hsum := card_sdiff_add_card_inter (N p.1 ∩ N p.2) T
              rw [inter_comm _ T] at hsum
              omega
       _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole]
            simp [residual, sq, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc]

theorem global_second_deficit_le {N : V → Finset V} (hs : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (T : V → Finset V) (t L : ℕ) :
    (∑ a, (t * (N a).card^2 - (∑ b ∈ T a, (codeg N a b)^2))) ≤
      t * (∑ p : V × V, (t - codeg N p.1 p.2)) + L * (∑ a, (N a).card^2) +
      t * ∑ a, residual N (T a) L a := by
  classical
  calc _ ≤ ∑ a, ((∑ p ∈ N a ×ˢ N a, (t - codeg N p.1 p.2)) + L * (N a).card^2 +
              t * residual N (T a) L a) := sum_le_sum (fun a _ ↦ lamp_second_deficit_le hs (T a) t L a)
       _ = (∑ p : V × V, (codeg N p.1 p.2 * (t - codeg N p.1 p.2))) +
              (L * (∑ a, (N a).card^2) + t * ∑ a, residual N (T a) L a) := by
            rw [sum_add_distrib, sum_add_distrib, wedge_sum hs (fun p ↦ t - codeg N p.1 p.2)]
            simp [nsmul_eq_mul, ← mul_sum, add_assoc]
       _ ≤ _ := by
            rw [add_assoc]
            apply Nat.add_le_add_right
            rw [mul_sum]
            apply sum_le_sum
            intro p _
            by_cases h : codeg N p.1 p.2 ≤ t
            · exact Nat.mul_le_mul_right _ h
            · simp [Nat.sub_eq_zero_of_le (by omega : t ≤ codeg N p.1 p.2)]

theorem global_first_excess_sq_le {N : V → Finset V} (hs : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (k B : ℕ) (T : V → Finset V) (hB : ∀ a, (T a).card ≤ B) :
    (∑ a, ((∑ b ∈ T a, codeg N a b) - k * (N a).card))^2 ≤
      (B * 2^B)^2 * Fintype.card V * ∑ p ∈ above N k univ, codeg N p.1 p.2 := by
  classical
  let q (a : V) := (above N k (N a)).card
  have hp (a : V) : (∑ b ∈ T a, codeg N a b) - k * (N a).card ≤ B * 2^B * (q a).sqrt := by
    have hu := lamp_first_le hs k (T a) a
    have hlim := Nat.mul_le_mul (hB a) (Nat.pow_le_pow_right (n := 2) (by omega) (hB a))
    have hlim' := Nat.mul_le_mul_right (q a).sqrt hlim
    dsimp [q] at *
    omega
  have he : (∑ a, ((∑ b ∈ T a, codeg N a b) - k * (N a).card)) ≤ B * 2^B * ∑ a, (q a).sqrt := by
    rw [mul_sum]; exact sum_le_sum (fun a _ ↦ hp a)
  have hj : (∑ a, (q a).sqrt)^2 ≤ Fintype.card V * ∑ a, q a :=
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a ↦ (q a).sqrt)).trans
      (by simp only [card_univ, Nat.cast_id, sq]; gcongr with a; exact Nat.sqrt_le _)
  have := Nat.mul_le_mul_left ((B*2^B)^2) hj
  rw [← sum_above_eq hs, mul_assoc]
  exact (Nat.pow_le_pow_left he 2).trans <| by simpa [mul_pow] using this

end Erdos713.NearMoments

namespace Erdos713.BallStats

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

noncomputable def first (T : V → Finset V) (m : V → V → ℝ) (a : V) : ℝ :=
  ∑ b ∈ T a, m a b

noncomputable def second (T : V → Finset V) (m : V → V → ℝ) (a : V) : ℝ :=
  ∑ b ∈ T a, (m a b)^2

noncomputable def up (T : V → Finset V) (m : V → V → ℝ) (d : V → ℝ) (t : ℝ) (a : V) : ℝ :=
  max (first T m a - t * d a) 0

noncomputable def down (T : V → Finset V) (m : V → V → ℝ) (d : V → ℝ) (t : ℝ) (a : V) : ℝ :=
  max (t * (d a)^2 - second T m a) 0

noncomputable def ball (d : V → ℝ) (m : V → V → ℝ) (a : V) (r : ℝ) : Finset V :=
  univ.filter (fun b ↦ d a + d b - 2 * m a b ≤ r)

theorem markov (s : Finset V) (f : V → ℝ) (z : ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    ((s.filter (fun a ↦ z < f a)).card : ℝ) * z ≤ ∑ a ∈ s, f a := by
  classical
  calc _ = ∑ _a ∈ s.filter (fun a ↦ z < f a), z := by simp
       _ ≤ ∑ a ∈ s.filter (fun a ↦ z < f a), f a :=
            sum_le_sum (fun _ ha ↦ (mem_filter.mp ha).2.le)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a ha _ ↦ hf a ha)

theorem many_high (s : Finset V) (w : V → ℝ) {ε t d : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/1000) (ht : 0 ≤ t)
    (hd : |d-1| ≤ ε) (hw : ∀ b ∈ s, 0 ≤ w b ∧ w b ≤ d)
    (h1 : ∑ b ∈ s, w b ≤ t*d+ε^2*t)
    (h2 : t*d^2-ε^2*t ≤ ∑ b ∈ s, (w b)^2) :
    (1-16*ε)*t ≤ ((s.filter (fun b ↦ d-ε ≤ w b)).card : ℝ) := by
  classical
  obtain ⟨hdl,hdu⟩ := abs_le.mp hd
  have hd0 : 0 < d := by linarith
  have hd2 : d ≤ 2 := by linarith
  have hh : 1/2 ≤ d^2 := by nlinarith [sq_nonneg (d-1)]
  have hdef : (∑ b ∈ s, w b*(d-w b)) ≤ 3*ε^2*t := by
    calc _ = d * (∑ b ∈ s, w b) - ∑ b ∈ s, (w b)^2 := by
               simp only [mul_sub, sum_sub_distrib, ← sum_mul, sq]; ring
         _ ≤ _ := by
           nlinarith only [mul_le_mul_of_nonneg_left h1 hd0.le, h2,
             mul_le_mul_of_nonneg_right hd2 (mul_nonneg (sq_nonneg ε) ht)]
  let S := s.filter (fun b ↦ d-ε ≤ w b)
  have hm : ε * (∑ b ∈ s, (w b)^2) ≤ ε*d^2*(S.card:ℝ) +
      2*(∑ b ∈ s, w b*(d-w b)) := by
    calc _ = ∑ b ∈ s, ε*(w b)^2 := mul_sum ..
         _ ≤ ∑ b ∈ s, ((if d-ε ≤ w b then 1 else 0) * (ε*d^2) + 2*(w b*(d-w b))) := by
              apply sum_le_sum
              intro b hb
              obtain ⟨hwb,hwbd⟩ := hw b hb
              have hn := mul_nonneg hwb (sub_nonneg.mpr hwbd)
              split_ifs with h
              · simp only [one_mul]
                nlinarith only [hn, mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hwbd) hε.le]
              · simp only [zero_mul, zero_add]; push Not at h
                nlinarith only [mul_le_mul_of_nonneg_right h.le hwb,
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hwbd.trans hd2) hwb) hε.le]
         _ = _ := by
              rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_boole]; ring
  have hav : (d^2-ε^2-6*ε)*t ≤ d^2*(S.card:ℝ) := by
    apply le_of_mul_le_mul_left (a := ε) _ hε
    nlinarith only [mul_le_mul_of_nonneg_left h2 hε.le, hm, hdef]
  have hee : ε^2+6*ε ≤ d^2*(16*ε) := by
    have he1 : ε ≤ 1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hh hε.le, mul_le_mul_of_nonneg_right he1 hε.le]
  change (1-16*ε)*t ≤ (S.card:ℝ)
  apply le_of_mul_le_mul_left (a := d^2) _ (sq_pos_of_pos hd0)
  nlinarith only [mul_le_mul_of_nonneg_right hee ht, hav]

noncomputable def lost (T : V → Finset V) (m : V → V → ℝ) (I : Finset V) (a : V) : ℝ :=
  ∑ b ∈ I ∩ T a, m a b

theorem sum_lost (T : V → Finset V) (m : V → V → ℝ) (I : Finset V)
    (hs : ∀ a b, b ∈ T a ↔ a ∈ T b) (hm : ∀ a b, m a b = m b a) :
    ∑ a, lost T m I a = ∑ b ∈ I, first T m b := by
  classical
  unfold first lost
  calc _ = ∑ b ∈ I, ∑ a ∈ T b, m a b := by
            apply sum_comm'; intro a b; simp only [mem_univ, true_and, mem_inter, hs a b]; tauto
       _ = _ := sum_congr rfl (fun b _ ↦ sum_congr rfl (fun a _ ↦ hm a b))

section Row

variable {T : V → Finset V} {d : V → ℝ} {m : V → V → ℝ} {t ε : ℝ}

theorem small_ball (hε : 0 < ε) (hε' : ε ≤ 1/1000) (ht : 0 ≤ t)
    (hw : ∀ a b, 0 ≤ m a b ∧ m a b ≤ d a) (a : V)
    (hd : |d a-1| ≤ ε) (hu : up T m d t a ≤ ε^2*t) (hl : down T m d t a ≤ ε^2*t)
    (herr : lost T m (univ.filter (fun b ↦ ε < |d b-1|)) a ≤ ε*t) :
    (1-18*ε)*t ≤ ((ball d m a (5*ε)).card : ℝ) := by
  classical
  let S := (T a).filter (fun b ↦ d a-ε ≤ m a b)
  let I := univ.filter (fun b ↦ ε < |d b-1|)
  have h1 := le_trans (le_max_left _ 0) hu
  have h2 := le_trans (le_max_left _ 0) hl
  have hhi : (1-16*ε)*t ≤ (S.card:ℝ) := many_high _ _ hε hε' ht hd
    (fun b _ ↦ hw a b) (by change first T m a ≤ _; linarith)
    (by change _ ≤ second T m a; linarith)
  obtain ⟨hdl,hdu⟩ := abs_le.mp hd
  have hI : ((S ∩ I).card : ℝ) ≤ 2*ε*t := by
    have hSI : S ∩ I ⊆ I ∩ T a := by
      intro b hb; obtain ⟨hs,hi⟩ := mem_inter.mp hb
      exact mem_inter.mpr ⟨hi,(mem_filter.mp hs).1⟩
    have hc : ((S ∩ I).card : ℝ) * (1/2) ≤ lost T m I a := by
      calc _ = ∑ _b ∈ S ∩ I, (1/2:ℝ) := by simp
           _ ≤ ∑ b ∈ S ∩ I, m a b := by
                apply sum_le_sum; intro b hb
                have hb' := (mem_filter.mp (mem_inter.mp hb).1).2
                linarith
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSI (fun b _ _ ↦ (hw a b).1)
    change lost T m I a ≤ _ at herr; linarith
  have hsub : S \ I ⊆ ball d m a (5*ε) := by
    intro b hb
    obtain ⟨hs,hi⟩ := mem_sdiff.mp hb
    have hm' := (mem_filter.mp hs).2
    have hi' : |d b-1| ≤ ε := by simpa [I] using hi
    have hb' := (abs_le.mp hi').2
    simp only [ball, mem_filter, mem_univ, true_and]
    linarith
  have hspl : (((S \ I).card:ℝ) + ((S ∩ I).card:ℝ)) = (S.card:ℝ) := by
    exact_mod_cast card_sdiff_add_card_inter S I
  have hle : ((S \ I).card:ℝ) ≤ ((ball d m a (5*ε)).card:ℝ) := by exact_mod_cast card_le_card hsub
  linarith

theorem large_ball (hε : 0 < ε) (hε' : ε ≤ 1/1000) (ht : 0 ≤ t)
    (hw : ∀ a b, 0 ≤ m a b ∧ m a b ≤ d b) (a : V)
    (hlist : ∀ b, 1/2 ≤ m a b → b ∈ T a)
    (hd : |d a-1| ≤ ε) (hu : up T m d t a ≤ ε^2*t) :
    ((ball d m a (15*ε)).card : ℝ) ≤ (1+20*ε)*t := by
  classical
  obtain ⟨hdl,hdu⟩ := abs_le.mp hd
  let S := ball d m a (15*ε)
  have hc (b) (hb : b ∈ S) : 1-16*ε ≤ m a b := by
    have := (mem_filter.mp hb).2
    linarith only [this,hdl,(hw a b).2]
  have hS : S ⊆ T a := fun b hb ↦ hlist b (by linarith only [hc b hb,hε'])
  have h1 := le_trans (le_max_left _ 0) hu
  have hm : first T m a ≤ t*(1+2*ε) := by
    have hd' : d a ≤ 1+ε := by linarith
    have he : ε^2 ≤ ε := by nlinarith [mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1) hε.le]
    nlinarith only [h1,mul_le_mul_of_nonneg_left hd' ht,mul_le_mul_of_nonneg_right he ht]
  have hsum : (S.card:ℝ)*(1-16*ε) ≤ first T m a := by
    calc _ = ∑ _b ∈ S, (1-16*ε) := by simp; ring
         _ ≤ ∑ b ∈ S, m a b := sum_le_sum hc
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun b _ _ ↦ (hw a b).1)
  change (S.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right (a := 1-16*ε) _ (by linarith only [hε'])
  have he : 1+2*ε ≤ (1+20*ε)*(1-16*ε) := by
    nlinarith [mul_le_mul_of_nonneg_right hε' hε.le]
  nlinarith only [hsum,hm,mul_le_mul_of_nonneg_right he ht]

end Row

theorem good_centers (T : V → Finset V) (d : V → ℝ) (m : V → V → ℝ) {t ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/1000) (ht : 0 < t)
    (hw : ∀ a b, 0 ≤ m a b ∧ m a b ≤ d a)
    (hms : ∀ a b, m a b = m b a) (hTs : ∀ a b, b ∈ T a ↔ a ∈ T b)
    (hlist : ∀ a b, 1/2 ≤ m a b → b ∈ T a)
    (hD : (∑ a, |d a-1|) ≤ ε^4 * Fintype.card V)
    (hU : (∑ a, up T m d t a) ≤ ε^4 * t * Fintype.card V)
    (hL : (∑ a, down T m d t a) ≤ ε^4 * t * Fintype.card V) :
    ∃ G : Finset V, (1-4*ε^2) * Fintype.card V ≤ (G.card:ℝ) ∧
      ∀ a ∈ G, |d a-1| ≤ ε ∧
        (1-18*ε)*t ≤ ((ball d m a (5*ε)).card:ℝ) ∧
        ((ball d m a (15*ε)).card:ℝ) ≤ (1+20*ε)*t := by
  classical
  let I := univ.filter (fun a ↦ ε < |d a-1|)
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := by positivity
  have hI : (I.card:ℝ) ≤ ε^3 * n := by
    apply le_of_mul_le_mul_right (a := ε) _ hε
    calc _ ≤ ∑ a, |d a-1| := markov univ _ _ (fun _ _ ↦ abs_nonneg _)
         _ ≤ _ := hD.trans (le_of_eq <| by dsimp [n]; ring)
  have hID : ∑ b ∈ I, d b ≤ (ε^3+ε^4)*n := by
    calc _ ≤ ∑ b ∈ I, (1+|d b-1|) := by
              apply sum_le_sum; intro b _; linarith [le_abs_self (d b-1)]
         _ = (I.card:ℝ) + ∑ b ∈ I, |d b-1| := by simp [sum_add_distrib]
         _ ≤ _ := by
           have hsub := sum_le_sum_of_subset_of_nonneg (s := I) (t := univ) (f := fun b ↦ |d b-1|)
             (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
           change _ ≤ ε^4*n at hD
           nlinarith only [hsub,hD,hI]
  let z := lost T m I
  have hz (a : V) : 0 ≤ z a := sum_nonneg (fun b _ ↦ (hw a b).1)
  have hZ : ∑ a, z a ≤ (ε^3+2*ε^4)*t*n := by
    calc _ = ∑ b ∈ I, first T m b := sum_lost T m I hTs hms
         _ ≤ ∑ b ∈ I, (t * d b + up T m d t b) := by
              apply sum_le_sum; intro b _
              have := le_max_left (first T m b - t*d b) 0
              dsimp [up]; linarith
         _ = t * (∑ b ∈ I, d b) + ∑ b ∈ I, up T m d t b := by rw [sum_add_distrib, ← mul_sum]
         _ ≤ _ := by
           have hsub := sum_le_sum_of_subset_of_nonneg (s := I) (t := univ) (f := up T m d t)
             (subset_univ _) (fun _ _ _ ↦ le_max_right _ _)
           change _ ≤ ε^4*t*n at hU
           nlinarith only [hsub,hU,mul_le_mul_of_nonneg_left hID ht.le]
  let P (a : V) := |d a-1| / ε + up T m d t a / (ε^2*t) +
    down T m d t a / (ε^2*t) + z a / (ε*t)
  have hU0 (a) : 0 ≤ up T m d t a := le_max_right _ _
  have hL0 (a) : 0 ≤ down T m d t a := le_max_right _ _
  have hfrac (a : V) : (0 ≤ |d a-1|/ε) ∧ (0 ≤ up T m d t a/(ε^2*t)) ∧
      (0 ≤ down T m d t a/(ε^2*t)) ∧ (0 ≤ z a/(ε*t)) :=
    ⟨by positivity, div_nonneg (hU0 _) (by positivity),
      div_nonneg (hL0 _) (by positivity), div_nonneg (hz _) (by positivity)⟩
  have hP0 (a : V) : 0 ≤ P a := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hfrac a
    dsimp [P]; positivity
  have hP : ∑ a, P a ≤ 4*ε^2*n := by
    change _ ≤ ε^4*n at hD
    change _ ≤ ε^4*t*n at hU hL
    have he : 0 < ε^2*t := by positivity
    have he' : 0 < ε*t := by positivity
    have h₁ : (∑ a, |d a-1|)/ε ≤ ε^3*n := by apply (div_le_iff₀ hε).mpr; nlinarith only [hD]
    have h₂ : (∑ a, up T m d t a)/(ε^2*t) ≤ ε^2*n := by apply (div_le_iff₀ he).mpr; nlinarith only [hU]
    have h₃ : (∑ a, down T m d t a)/(ε^2*t) ≤ ε^2*n := by apply (div_le_iff₀ he).mpr; nlinarith only [hL]
    have h₄ : (∑ a, z a)/(ε*t) ≤ (ε^2+2*ε^3)*n := by apply (div_le_iff₀ he').mpr; nlinarith only [hZ]
    have hδ : 3*ε^3 ≤ ε^2 := by nlinarith only [mul_le_mul_of_nonneg_right hε' (sq_nonneg ε), sq_nonneg ε]
    simp only [P,sum_add_distrib, ← sum_div]
    nlinarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hδ hn]
  let F := univ.filter (fun a ↦ 1 < P a)
  refine ⟨univ \ F, ?_, ?_⟩
  · have hF : (F.card:ℝ) ≤ 4*ε^2*n := by
      simpa [F] using (markov univ P 1 (fun a _ ↦ hP0 a)).trans hP
    have hS : ((univ \ F).card:ℝ) + (F.card:ℝ) = n := by
      dsimp [n]; exact_mod_cast (card_sdiff_add_card_eq_card (s := F) (t := univ) (subset_univ _)).trans card_univ
    change (1-4*ε^2)*n ≤ _; nlinarith only [hF,hS]
  · intro a ha
    have hp : P a ≤ 1 := by simpa [F] using (mem_sdiff.mp ha).2
    dsimp [P] at hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hfrac a
    have H₁ : |d a-1| ≤ ε := by
      simpa using (div_le_iff₀ hε).mp (by linarith only [hp,h₂,h₃,h₄] : |d a-1|/ε ≤ 1)
    have H₂ : up T m d t a ≤ ε^2*t := by
      simpa using (div_le_iff₀ (by positivity : 0 < ε^2*t)).mp
        (by linarith only [hp,h₁,h₃,h₄] : up T m d t a/(ε^2*t) ≤ 1)
    have H₃ : down T m d t a ≤ ε^2*t := by
      simpa using (div_le_iff₀ (by positivity : 0 < ε^2*t)).mp
        (by linarith only [hp,h₁,h₂,h₄] : down T m d t a/(ε^2*t) ≤ 1)
    have H₄ : z a ≤ ε*t := by
      simpa using (div_le_iff₀ (by positivity : 0 < ε*t)).mp
        (by linarith only [hp,h₁,h₂,h₃] : z a/(ε*t) ≤ 1)
    exact ⟨H₁, small_ball hε hε' ht.le hw a H₁ H₂ H₃ H₄,
      large_ball hε hε' ht.le (fun x y ↦ ⟨(hw x y).1, by rw [hms x y]; exact (hw y x).2⟩)
        a (hlist a) H₁ H₂⟩

end Erdos713.BallStats

namespace Erdos713.RawBalls

open Finset NearMoments BallStats
open scoped Classical symmDiff

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V]

noncomputable abbrev d (N : V → Finset V) (D : ℝ) (a : V) : ℝ := (N a).card / D

noncomputable abbrev m (N : V → Finset V) (D : ℝ) (a b : V) : ℝ := codeg N a b / D

private theorem cast_sub_pos (a b : ℕ) : (↑(a-b) : ℝ) = max ((a:ℝ)-b) 0 := by
  cases le_total b a with
  | inl h => simp [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  | inr h => simp [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

theorem up_eq (N T : V → Finset V) {D : ℝ} (hD : 0 < D) (t : ℕ) (a : V) :
    up T (m N D) (d N D) t a =
      (((∑ b ∈ T a, codeg N a b) - t * (N a).card : ℕ) : ℝ) / D := by
  classical
  rw [cast_sub_pos, ← max_div_div_right hD.le]
  simp [up, first, m, d, ← sum_div, ← sub_div, mul_div_assoc, ← mul_div_assoc]

theorem down_eq (N T : V → Finset V) {D : ℝ} (_hD : 0 < D) (t : ℕ) (a : V) :
    down T (m N D) (d N D) t a =
      ((t*(N a).card^2 - (∑ b ∈ T a, (codeg N a b)^2) : ℕ) : ℝ) / D^2 := by
  classical
  rw [cast_sub_pos, ← max_div_div_right (sq_nonneg D)]
  simp [down, second, d, m, div_pow, ← sum_div, ← sub_div, ← mul_div_assoc]

noncomputable def overMass (N : V → Finset V) (k : ℕ) : ℕ :=
  ∑ p ∈ above N k univ, codeg N p.1 p.2

noncomputable def pairDef (N : V → Finset V) (t : ℕ) : ℕ :=
  ∑ p : V × V, (t - codeg N p.1 p.2)

noncomputable def resTotal (N T : V → Finset V) (L : ℕ) : ℕ :=
  ∑ a, residual N (T a) L a

noncomputable def dsum (N : V → Finset V) : ℕ := ∑ a, (N a).card

noncomputable def dsq (N : V → Finset V) : ℕ := ∑ a, (N a).card^2

noncomputable def B (N : V → Finset V) (a : V) (r : ℝ) : Finset V :=
  univ.filter (fun b ↦ ((N a ∆ N b).card : ℝ) ≤ r)

theorem ball_eq (N : V → Finset V) {D : ℝ} (hD : 0 < D) (a : V) (r : ℝ) :
    ball (d N D) (m N D) a r = B N a (r*D) := by
  classical
  ext b; simp only [ball,B,mem_filter,mem_univ,true_and,d,m, ← mul_div_assoc, ← add_div, ← sub_div, div_le_iff₀ hD]
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have he : (ham N a b:ℝ) + 2*(codeg N a b:ℝ) = (N a).card + (N b).card := by
    exact_mod_cast ham_add_two_codeg N a b
  change (((N a).card:ℝ) + (N b).card - 2*(codeg N a b:ℝ) ≤ _) ↔ ((ham N a b:ℝ) ≤ _)
  constructor <;> intro h <;> linarith

theorem raw_budgets (N T : V → Finset V) (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    {D : ℝ} (hD : 0 < D) (t k L K : ℕ) (hTK : ∀ a, (T a).card ≤ K) :
    (∑ a, up T (m N D) (d N D) t a) * D ≤
        Real.sqrt ((K * 2^K : ℕ)^2 * Fintype.card V * overMass N k : ℕ) +
          (↑(k-t):ℝ) * dsum N ∧
    (∑ a, down T (m N D) (d N D) t a) * D^2 ≤
      (t * pairDef N t + L * dsq N + t * resTotal N T L : ℕ) := by
  classical
  simp only [up_eq N T hD,down_eq N T hD,←sum_div,div_mul_cancel₀ _ hD.ne',
    div_mul_cancel₀ _ (sq_pos_of_pos hD).ne', ← Nat.cast_sum]
  constructor
  · let S (a) := ∑ b ∈ T a, codeg N a b
    let E (a) := S a - k*(N a).card
    have H : (((∑ a, E a):ℕ):ℝ)^2 ≤ (((K*2^K)^2*Fintype.card V*overMass N k:ℕ):ℝ) := by
      exact_mod_cast global_first_excess_sq_le hs k K T hTK
    have hz : (∑ a, (S a - t*(N a).card)) ≤ (∑ a, E a) + (k-t)*dsum N := by
      unfold dsum
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro a _
      dsimp [E]; rw [Nat.sub_mul]; omega
    change (((∑ a, (S a - t*(N a).card)):ℕ):ℝ) ≤ _
    have hz' : (((∑ a, (S a - t*(N a).card)):ℕ):ℝ) ≤ (∑ a, E a : ℕ) + (↑(k-t):ℝ)*dsum N := by
      exact_mod_cast hz
    linarith only [hz', Real.le_sqrt_of_sq_le H]
  · exact_mod_cast global_second_deficit_le hs T t L

theorem finite_balls (N T : V → Finset V) {D ε : ℝ} {t k L K : ℕ}
    (hs : ∀ a b, b ∈ N a ↔ a ∈ N b) (hTs : ∀ a b, b ∈ T a ↔ a ∈ T b)
    (hTK : ∀ a, (T a).card ≤ K)
    (hD : 0 < D) (hscale : D^2 = (t:ℝ)*Fintype.card V) (ht : 0 < t)
    (hε : 0 < ε) (hε' : ε ≤ 1/1000)
    (hlist : ∀ a b, D/2 ≤ (codeg N a b:ℝ) → b ∈ T a)
    (hk : (↑(k-t):ℝ) ≤ (ε^4/4)*t) (hL : (L:ℝ) ≤ (ε^4/8)*t)
    (hreg : (∑ a, |d N D a - 1|) ≤ ε^4 * Fintype.card V)
    (hd2 : (dsq N:ℝ) ≤ 2*t*(Fintype.card V:ℝ)^2)
    (hdef : (pairDef N t:ℝ) ≤ (ε^4/4)*t*(Fintype.card V:ℝ)^2)
    (hres : (resTotal N T L:ℝ) ≤ (ε^4/4)*t*(Fintype.card V:ℝ)^2)
    (htail : ((K*2^K:ℕ):ℝ)^2 * overMass N k ≤
      (ε^8/16)*(t:ℝ)^3*(Fintype.card V:ℝ)^2) :
    ∃ A : Finset V, (1-4*ε^2)*(Fintype.card V:ℝ) ≤ (A.card:ℝ) ∧
      ∀ a ∈ A, |d N D a - 1| ≤ ε ∧
        (1-18*ε)*t ≤ ((B N a (5*ε*D)).card:ℝ) ∧
        ((B N a (15*ε*D)).card:ℝ) ≤ (1+20*ε)*t := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := by positivity
  have ht' : 0 < (t:ℝ) := by positivity
  change D^2 = (t:ℝ)*n at hscale
  change _ ≤ ε^4*n at hreg
  change _ ≤ 2*t*n^2 at hd2
  change _ ≤ (ε^4/4)*t*n^2 at hdef hres
  change _ ≤ (ε^8/16)*(t:ℝ)^3*n^2 at htail
  have hd1 : (dsum N:ℝ) ≤ 2*D*n := by
    have hx : (∑ a, d N D a) ≤ 2*n := by
      calc _ ≤ ∑ a, (1+|d N D a-1|) := by
                  apply sum_le_sum; intro a _; linarith [le_abs_self (d N D a-1)]
           _ = n+∑ a, |d N D a-1| := by simp [sum_add_distrib,n]
           _ ≤ _ := by
             have he : ε^4 ≤ 1 := pow_le_one₀ hε.le (by linarith)
             linarith [mul_le_mul_of_nonneg_right he hn]
    simp only [d, ←sum_div, ← Nat.cast_sum] at hx
    have := (div_le_iff₀ hD).mp hx
    simpa [dsum, mul_comm, mul_left_comm, mul_assoc] using this
  have hrad : Real.sqrt ((K*2^K:ℕ)^2 * Fintype.card V * overMass N k : ℕ) ≤
      ε^4/4*(t:ℝ)*n*D := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    push_cast
    change _ * n * _ ≤ _
    calc _ ≤ n*((ε^8/16)*(t:ℝ)^3*n^2) := by
              have hmul := mul_le_mul_of_nonneg_left htail hn
              push_cast at hmul
              nlinarith only [hmul]
         _ = _ := by rw [mul_pow, hscale]; ring
  obtain ⟨hu,hl⟩ := raw_budgets N T hs hD t k L K hTK
  have hu' : (∑ a, up T (m N D) (d N D) t a) ≤ ε^4*t*n := by
    apply le_of_mul_le_mul_right (a := D) _ hD
    nlinarith only [hu,hrad,mul_le_mul hk hd1 (by positivity : 0 ≤ (dsum N:ℝ))
      (by positivity : 0 ≤ (ε^4/4)*(t:ℝ)),mul_nonneg (by positivity : 0 ≤ (ε^4)*(t:ℝ)*n) hD.le]
  have hl' : (∑ a, down T (m N D) (d N D) t a) ≤ ε^4*t*n := by
    apply le_of_mul_le_mul_right (a := D^2) _ (sq_pos_of_pos hD)
    push_cast at hl
    rw [hscale] at *
    nlinarith only [hl,mul_le_mul_of_nonneg_left hdef ht'.le,
      mul_le_mul hL hd2 (by positivity : 0 ≤ (dsq N:ℝ)) (by positivity : 0 ≤ (ε^4/8)*(t:ℝ)),
      mul_le_mul_of_nonneg_left hres ht'.le, sq_nonneg (ε^2*(t:ℝ)*n)]
  obtain ⟨A,hc,hA⟩ := good_centers T (d N D) (m N D) hε hε' ht'
    (fun a b ↦ ⟨by dsimp [m]; positivity, div_le_div_of_nonneg_right (by exact_mod_cast codeg_le N a b) hD.le⟩)
    (fun a b ↦ by simp only [m,codeg_comm N a b]) hTs
    (fun a b hab ↦ hlist a b <| by
      have := (le_div_iff₀ hD).mp hab
      linarith only [this]) hreg hu' hl'
  exact ⟨A,hc,fun a ha ↦ by simpa only [ball_eq N hD] using hA a ha⟩

end Erdos713.RawBalls
