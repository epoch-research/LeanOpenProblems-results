import Submission.Play

/-!
# Soundness of a random deal

We isolate any one key by a product decomposition of the sample space. Its
value is uniform, even conditional on the values of all the other keys.
Also, for a fixed deal each position acts by a permutation on the starting
point. These two facts let us sum the individual failure bounds.
-/

namespace EP713
open Finset
open scoped Classical BigOperators

namespace SoundBound
open Round
noncomputable section

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {ε : ℝ}

private lemma avg_prod (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a, b) := by
  simpa only [univ_product_univ] using expect_product univ univ f

private lemma likely_fst [Nonempty B] {P : A → Prop} (h : Likely ε P) :
    Likely ε (fun z : A × B => P z.1) := by
  unfold Likely
  rw [avg_prod]
  simp_rw [Fintype.expect_const]
  exact h

private lemma likely_imp {C : Prop} {P : A → Prop} (he : 0 ≤ ε) (h : C → Likely ε P) :
    Likely ε (fun a => C → P a) := by
  by_cases hc : C
  · exact (h hc).mono fun _ ha _ => ha
  · simpa [Likely, hc, err] using he

private lemma likely_all {P : A → I → Prop} (h : ∀ i, Likely ε (fun a => P a i)) :
    Likely (Fintype.card I * ε) (fun a => ∀ i, P a i) := by
  have h₁ (a : A) : err (∀ i, P a i) ≤ ∑ i, err (P a i) := by
    by_cases ha : ∀ i, P a i
    · rw [err, if_pos ha]
      exact sum_nonneg fun _ _ => err_nonneg _
    · obtain ⟨i, hi⟩ := not_forall.mp ha
      have ht : err (P a i) ≤ ∑ j, err (P a j) :=
        single_le_sum (f := fun j => err (P a j)) (fun _ _ => err_nonneg _) (mem_univ i)
      simpa only [err, if_neg ha, if_neg hi] using ht
  unfold Likely
  refine (expect_le_expect (fun a _ => h₁ a)).trans ?_
  rw [expect_sum_comm, ← card_univ, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun i _ => h i)

variable {V X : Type} {G : SimpleGraph V} {k : ℕ}

/-- The nested tuples of codes are simply a table indexed by keys. -/
private def table (k : ℕ) (V : Type) : Deal k V ≃ (Key k → V) where
  toFun := keyVal
  invFun f :=
    let a : Fin 5 → Codes k V := fun i j r => f ((i, j), r)
    (a 0, (a 1, a 2, a 3), a 4)
  left_inv _ := rfl
  right_inv f := by
    funext ⟨⟨i, j⟩, r⟩
    fin_cases i <;> rfl

variable [Fintype V] [Nonempty V]

omit [Nonempty V] in
/-- Condition on all entries except `i`, then average the entry at `i`. -/
private lemma split_key (i : Key k) (f : V → ({j : Key k // j ≠ i} → V) → ℝ) :
    (𝔼 s : Deal k V, f (keyVal s i) (fun j => keyVal s j)) = 𝔼 a, 𝔼 c, f c a := by
  calc
    _ = (𝔼 z : V × ({j : Key k // j ≠ i} → V), f z.1 z.2) :=
      Fintype.expect_equiv ((table k V).trans (Equiv.funSplitAt i V)) _ _ fun _ => rfl
    _ = _ := by rw [avg_prod, expect_comm]

private lemma avg_key (i : Key k) (f : V → ℝ) :
    (𝔼 s : Deal k V, f (keyVal s i)) = 𝔼 c, f c :=
  (split_key i (fun c _ => f c)).trans (Fintype.expect_const _)

private lemma likely_key (i : Key k) {P : V → Prop} (h : Likely ε P) :
    Likely ε (fun s : Deal k V => P (keyVal s i)) :=
  (avg_key i (fun c => err (P c))).le.trans h

private lemma likely_pair {i j : Key k} (hne : i ≠ j) (P : V → V → Prop)
    (h : ∀ b, Likely ε (fun c => P c b)) :
    Likely ε (fun s : Deal k V => P (keyVal s i) (keyVal s j)) :=
  (split_key i (fun c a => err (P c (a ⟨j, hne.symm⟩)))).le.trans
    (expect_le univ_nonempty fun a _ => h (a ⟨j, hne.symm⟩))

variable [Fintype X]

/-- At a fixed key and position the chart sees a uniform pair. -/
private lemma avg_position [NeZero k] (p : Chart G X) (i : Key k) (z : Pos (6*k)) :
    (𝔼 s : Deal k V, 𝔼 x, err (p.ok (keyVal s i) (showAt p s x z))) =
      𝔼 c, 𝔼 x, err (p.ok c x) := by
  calc
    _ = (𝔼 s : Deal k V, 𝔼 x, err (p.ok (keyVal s i) x)) :=
      expect_congr rfl fun s _ => Fintype.expect_equiv (visit (run p.F) s z) _ _ fun _ => rfl
    _ = _ := avg_key i (fun c => 𝔼 x, err (p.ok c x))

omit [Nonempty V] in
/-- Each point of a forbidden range costs `1 / |V|`; there are at most `|X|` of them. -/
private lemma likely_avoid [Nonempty X] (d : ℝ) (hsize : Fintype.card V = Fintype.card X ^ 2)
    (hq : 1 ≤ d * (Fintype.card X : ℝ)) (f : X → V) :
    Likely d (fun c => ∀ x, c ≠ f x) := by
  refine Likely.weaken (e := Fintype.card X * (1 / (Fintype.card V : ℝ))) ?_ ?_
  · apply likely_all
    intro x
    unfold Likely
    rw [Fintype.expect_eq_sum_div_card, sum_eq_single (f x)]
    · simp [err]
    · intro c _ hc
      simp [err, hc]
    · simp
  · have hx : 0 < (Fintype.card X : ℝ) := by positivity
    rw [hsize, Nat.cast_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), sq, ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hx.le

private lemma likely_safe [Nonempty X] (p : Chart G X) (d : ℝ) (hd : 0 ≤ d)
    (hsize : Fintype.card V = Fintype.card X ^ 2) (hq : 1 ≤ d * (Fintype.card X : ℝ)) :
    Likely (Fintype.card (Key k) * ((d+d)+(d+d) + Fintype.card (Key k) * (d+d)))
      (fun s : Deal k V => Safe p s) := by
  have hu (f : X → V) := likely_avoid d hsize hq f
  have hv (b : V) : Likely d (fun c => c ≠ b) :=
    (hu (fun _ => b)).mono fun _ h => h (Classical.arbitrary X)
  -- Four single-key tests, and two tests per ordered pair of distinct keys.
  let H (c : V) := (c ≠ p.L ∧ c ≠ p.M) ∧ (∀ x, c ≠ p.f x) ∧ ∀ x, c ≠ p.g x
  let T (c b : V) := c ≠ b ∧ ∀ x, c ≠ p.t b x
  have h₁ : Likely ((d+d)+(d+d)) H :=
    ((hv p.L).and (hv p.M)).and ((hu p.f).and (hu p.g))
  have h₂ (b : V) : Likely (d+d) (fun c => T c b) := (hv b).and (hu (p.t b))
  refine Likely.mono (p := fun s : Deal k V => ∀ i, H (keyVal s i) ∧
    ∀ j, i ≠ j → T (keyVal s i) (keyVal s j)) ?_ ?_
  · apply likely_all
    intro i
    refine (likely_key i h₁).and ?_
    apply likely_all
    intro j
    exact likely_imp (add_nonneg hd hd) fun hij => likely_pair hij T h₂
  · intro s h
    refine ⟨?_, fun i => (h i).1.1, fun i => (h i).1.2.1, fun i => (h i).1.2.2,
      fun i j hij => ((h i).2 j hij).2⟩
    intro i j hval
    by_contra hij
    exact ((h i).2 j hij).1 hval

variable [NeZero k]

private lemma likely_allowed (p : Chart G X) (d : ℝ)
    (hok : (𝔼 c, 𝔼 x, err (p.ok c x)) ≤ d) :
    Likely (Fintype.card (Key k) * (Fintype.card (Pos (6*k)) * d))
      (fun a : Deal k V × X => Allowed p a.1 a.2) := by
  unfold Allowed
  apply likely_all
  intro i
  apply likely_all
  intro z
  unfold Likely
  rw [avg_prod]
  exact (avg_position p i z).le.trans hok

omit [Nonempty V] in
private lemma likely_apart (p : Chart G X) (d : ℝ) (hd : 0 ≤ d)
    (hra : Rare (run (k:=k) p.F) (6*k) d) :
    Likely (Fintype.card (Pos (6*k)) * (Fintype.card (Pos (6*k)) * d))
      (fun a : Deal k V × X => ∀ z w : Pos (6*k), z ≠ w → ¬ (Terminal z ∧ Terminal w) →
        showAt p a.1 a.2 z ≠ showAt p a.1 a.2 w) := by
  apply likely_all
  intro z
  apply likely_all
  intro w
  refine likely_imp hd (fun hzw => likely_imp hd (fun ht => ?_))
  unfold Likely
  rw [avg_prod]
  exact hra z w hzw ht

private lemma estimate (K N d : ℝ) (hK : 0 ≤ K) (hN : 0 ≤ N) (hd : 0 ≤ d) :
    K * ((d+d)+(d+d) + K*(d+d)) + (K*(N*d) + N*(N*d)) ≤ (100*(K+N+1))^2 * d := by
  have h : 4*K + 2*K^2 + K*N + N^2 ≤ (100*(K+N+1))^2 := by
    nlinarith [mul_nonneg hK hN]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h hd)
  ring

end
end SoundBound

open SoundBound
variable {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} [NeZero k]
theorem likely_sound (p : Chart G X) (d : ℝ) (hd : 0 ≤ d) (hsize : Fintype.card V = Fintype.card X ^ 2)
    (hq : 1 ≤ d * (Fintype.card X:ℝ))
    (hok : (𝔼 c, 𝔼 x, Round.err (p.ok c x)) ≤ d)
    (hra : Rare (run (k:=k) p.F) (6*k) d) :
    (𝔼 s : Deal k V, 𝔼 x, Round.err (Sound p s x)) ≤
       (100*(Fintype.card (Key k) + Fintype.card (Pos (6*k)) + 1 : ℝ))^2 * d := by
  have hs := likely_fst (B := X) (likely_safe (k:=k) p d hd hsize hq)
  have ho := likely_allowed (k:=k) p d hok
  have ha := likely_apart p d hd hra
  have h := hs.and (ho.and ha)
  refine le_trans (avg_prod (fun a : Deal k V × X => Round.err (Sound p a.1 a.2))).symm.le ?_
  refine Round.Likely.weaken (h.mono (q := fun a => Sound p a.1 a.2) ?_) ?_
  · rintro a ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, h₃⟩
  · exact estimate _ _ _ (by positivity) (by positivity) hd

end EP713
