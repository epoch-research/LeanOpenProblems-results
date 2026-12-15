import Submission.Completion
import Submission.Recurrence

/-! # Pairwise completions with prescribed leading blocks -/

namespace Erdos376

/-- A base-`p` word begins with `n` followed by `B` zero digits. -/
def Prefix (p n B x : ℕ) : Prop := ∃ a : ℕ, x / p^a = n * p^B

private theorem prefix_of_range {p a b B x n : ℕ} (hp : 3 ≤ p) (hb : B < b)
    (h₁ : n*p^(a+b) ≤ x) (h₂ : x < n*p^(a+b) + 3*p^a) : Prefix p n B x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show B+1 ≤ b from hb)
  refine ⟨a+(i+1), Nat.div_eq_of_lt_le ?_ ?_⟩
  · convert h₁ using 1
    rw [mul_assoc, ← pow_add, show B+(a+(i+1)) = a+(B+1+i) by omega]
  rw [add_mul, mul_assoc, ← pow_add, show B+(a+(i+1)) = a+(B+1+i) by omega,
    one_mul, pow_add p a (i+1), mul_comm (p^a)]
  apply h₂.trans_le
  have hi : p^1 ≤ p^(i+1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at hi
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hp.trans hi)) _

private theorem ratio_tails {x y p q : ℕ} (hp : 0 < p)
    (h : Near 12 (x*p) (y*q)) (h' : Near 12 p q) : Near 4 x y := by
  have h₁ : Near 12 (y*q) (y*p) := by
    have hy : 0 < y := Nat.pos_of_mul_pos_right h.symm.pos
    exact ⟨by nlinarith [Nat.mul_lt_mul_of_pos_left h'.2 hy],
      by nlinarith [Nat.mul_lt_mul_of_pos_left h'.1 hy]⟩
  have h₂ : Near 4 (x*p) (y*p) := Near.trans h h₁
  unfold Near at h₂ ⊢
  simp only [← mul_assoc, Nat.mul_lt_mul_right hp] at h₂
  exact h₂

/-- The starts of two shifted intervals are close at the scale of the tails. -/
private def Aligned (n x d y e : ℕ) : Prop :=
  Near 4 x y ∧ 4*(n*d) < 4*(n*e)+y ∧ 4*(n*e) < 4*(n*d)+x

private theorem Aligned.flip {n x d y e : ℕ} (h : Aligned n x d y e) : Aligned n y e x d :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

private theorem aligned_aux {x y p q M n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hm : 12 ≤ M) (hm₁ : 4*n*p ≤ M) (hm₂ : 4*n*q ≤ M)
    (h : Near M (x*p) (y*q)) (h' : Near 12 p q) : Aligned n x (x*p) y (y*q) := by
  have e₁ := (h.weaken hm₂).1
  have e₂ := (h.weaken hm₁).2
  refine ⟨ratio_tails hp (h.weaken hm) h', (Nat.mul_lt_mul_right hq).mp ?_,
    (Nat.mul_lt_mul_right hp).mp ?_⟩ <;> nlinarith

private theorem aligned_powers {p a b q i j M n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hm : 12 ≤ M) (hm₁ : 4*n*p^b ≤ M) (hm₂ : 4*n*q^j ≤ M)
    (h : Near M (p^(a+b)) (q^(i+j))) (h' : Near 12 (p^b) (q^j)) :
    Aligned n (p^a) (p^(a+b)) (q^i) (q^(i+j)) := by
  rw [pow_add, pow_add] at h ⊢
  exact aligned_aux (pow_pos hp b) (pow_pos hq j) hm hm₁ hm₂ h h'

private theorem pair_window {p q r a b i j u v B n : ℕ}
    (hpo : Odd p) (hqo : Odd q) (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hpn : Low p n) (hqn : Low q n) (hb : B < b) (hj : B < j) (hv : B < v)
    (h : Aligned n (p^a) (p^(a+b)) (q^i) (q^(i+j)))
    (h' : Aligned n (p^a) (p^(a+b)) (r^u) (r^(u+v))) :
    ∃ m : ℕ, n*p^(a+b) < m ∧ Low p m ∧ Low q m ∧
      Prefix p n B m ∧ Prefix q n B m ∧ Prefix r n B m := by
  have pb : 1 < p^b := one_lt_pow₀ (by omega) (by omega)
  have qj : 1 < q^j := one_lt_pow₀ (by omega) (by omega)
  have pa := pow_pos (by omega : 0 < p) a
  have qi := pow_pos (by omega : 0 < q) i
  have ru := pow_pos (by omega : 0 < r) u
  obtain ⟨⟨f,g⟩,d,e⟩ := h
  obtain ⟨⟨f',g'⟩,d',e'⟩ := h'
  have hf := fills_of_comparable (a := a) (b := i) hpo hqo
    (by nlinarith [Nat.mul_le_mul_right (q^i) hp])
    (by nlinarith [Nat.mul_le_mul_right (p^a) hq])
  obtain ⟨x,y,hx,hy,hxp,hyq,he⟩ :=
    hf (n*p^(a+b) + p^a) (n*q^(i+j) + q^i) (by omega) (by omega)
  refine ⟨x + (n*p^(a+b) + p^a), by omega, ?_, ?_,
    prefix_of_range (a := a) hp hb (by omega) (by omega), prefix_of_range (a := i) hq hj (by omega) (by omega),
    prefix_of_range (a := u) hr hv (by omega) (by omega)⟩
  · rw [show n*p^(a+b) + p^a = p^a*(1+p^b*n) by rw [pow_add]; ring]
    exact low_append (by omega) (low_append (by omega) hpn (low_single (by omega)) pb) hxp hx
  · rw [he, show n*q^(i+j) + q^i = q^i*(1+q^j*n) by rw [pow_add]; ring]
    exact low_append (by omega) (low_append (by omega) hqn (low_single (by omega)) qj) hyq hy

/-- A common prescribed leading block for the three bases, including `B` guard digits. -/
def Window (n B m : ℕ) : Prop := Prefix 3 n B m ∧ Prefix 5 n B m ∧ Prefix 7 n B m

private theorem all_large {A M C D E : ℕ} (hM : 0 < M) (hC : 2*A < C)
    (hD : Near M C D) (hE : Near M C E) : A < C ∧ A < D ∧ A < E := by
  obtain ⟨hD',_⟩ := hD.weaken (show 1 ≤ M by omega)
  obtain ⟨hE',_⟩ := hE.weaken (show 1 ≤ M by omega)
  omega

/-- Arbitrarily far out, all three pairs have exact completions of the same
leading word, even if a long guard word is imposed in the third base. -/
theorem pairwise_windows {n : ℕ} (hn : 0 < n) (hn3 : Low 3 n) (hn5 : Low 5 n)
    (hn7 : Low 7 n) (B N : ℕ) :
    (∃ x > N, Window n B x ∧ Low 3 x ∧ Low 5 x) ∧
    (∃ y > N, Window n B y ∧ Low 3 y ∧ Low 7 y) ∧
    (∃ z > N, Window n B z ∧ Low 5 z ∧ Low 7 z) := by
  obtain ⟨b,j,v,hb,h₁,h₂,h₃⟩ := close_powers (2*7^B) 12 (by decide)
  obtain ⟨b',j',v'⟩ := all_large (by decide) hb h₁ h₂
  have Bb : B < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    ((Nat.pow_le_pow_left (by decide : 3 ≤ 7) B).trans_lt b')
  have Bj : B < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((Nat.pow_le_pow_left (by decide : 5 ≤ 7) B).trans_lt j')
  have Bv : B < v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp v'
  let M := 12 + 4*n*3^b + 4*n*5^j + 4*n*7^v
  have hM : 12 ≤ M := by unfold M; omega
  have hm₁ : 4*n*3^b ≤ M := by unfold M; omega
  have hm₂ : 4*n*5^j ≤ M := by unfold M; omega
  have hm₃ : 4*n*7^v ≤ M := by unfold M; omega
  obtain ⟨A,I,U,hA,k₁,k₂,k₃⟩ := close_powers (2*(N+3^b+5^j+7^v)) M (by omega)
  obtain ⟨A',I',U'⟩ := all_large (by omega) hA k₁ k₂
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right
    (by decide : 1 < 3)).mp (show 3^b ≤ 3^A by omega))
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right
    (by decide : 1 < 5)).mp (show 5^j ≤ 5^I by omega))
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right
    (by decide : 1 < 7)).mp (show 7^v ≤ 7^U by omega))
  rw [add_comm] at ha hi hu
  subst A I U
  have h35 := aligned_powers (by decide) (by decide) hM hm₁ hm₂ k₁ h₁
  have h37 := aligned_powers (by decide) (by decide) hM hm₁ hm₃ k₂ h₂
  have h57 := aligned_powers (by decide) (by decide) hM hm₂ hm₃ k₃ h₃
  have o3 : Odd 3 := by decide
  have o5 : Odd 5 := by decide
  have o7 : Odd 7 := by decide
  have big3 : N < n*3^(a+b) := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hn)
  have big5 : N < n*5^(i+j) := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hn)
  obtain ⟨x,hx,x3,x5,t3,t5,t7⟩ := pair_window o3 o5 (by decide) (by decide) (by decide)
    hn3 hn5 Bb Bj Bv h35 h37
  obtain ⟨y,hy,y3,y7,u3,u7,u5⟩ := pair_window o3 o7 (by decide) (by decide) (by decide)
    hn3 hn7 Bb Bv Bj h37 h35
  obtain ⟨z,hz,z5,z7,v5,v7,v3⟩ := pair_window o5 o7 (by decide) (by decide) (by decide)
    hn5 hn7 Bj Bv Bb h57 h35.flip
  exact ⟨⟨x,big3.trans hx,⟨t3,t5,t7⟩,x3,x5⟩,
    ⟨y,big3.trans hy,⟨u3,u5,u7⟩,y3,y7⟩,⟨z,big5.trans hz,⟨v3,v5,v7⟩,z5,z7⟩⟩

end Erdos376
