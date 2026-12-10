import FormalConjecturesUtil

/-! Padding an extremal construction by isolated vertices. -/

open Filter SimpleGraph

namespace Erdos571

lemma isContained_map_iff_of_no_isolated {V W X : Type*}
    (H : SimpleGraph X) (hH : ∀ x, ∃ y, H.Adj x y)
    (G : SimpleGraph V) (e : V ↪ W) :
    H ⊑ G.map e ↔ H ⊑ G := by
  classical
  constructor
  · rintro ⟨f⟩
    have hf : ∀ x, ∃ v, e v = f x := by
      intro x
      obtain ⟨y, hxy⟩ := hH x
      obtain ⟨v, w, _, hv, _⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hxy)
      exact ⟨v, hv⟩
    choose g hg using hf
    refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro a b hab
      apply map_adj_apply.mp
      rw [hg a, hg b]
      exact f.toHom.map_adj hab
    · intro a b hab
      change g a = g b at hab
      apply f.injective
      change f a = f b
      rw [← hg a, ← hg b, hab]
  · intro h
    exact h.trans ⟨(Embedding.map e G).toCopy⟩

lemma free_map_iff_of_no_isolated {V W X : Type*}
    (H : SimpleGraph X) (hH : ∀ x, ∃ y, H.Adj x y)
    (G : SimpleGraph V) (e : V ↪ W) :
    H.Free (G.map e) ↔ H.Free G := by
  exact not_congr (isContained_map_iff_of_no_isolated H hH G e)

lemma card_edges_le_extremal_of_card_le {V W : Type*} [Fintype V]
    (H : SimpleGraph W) (hH : ∀ w, ∃ z, H.Adj w z)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : H.Free G) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hn)
  have h := card_edgeFinset_le_extremalNumber
    ((free_map_iff_of_no_isolated H hH G e).mpr hG)
  simpa only [Fintype.card_fin, card_edgeFinset_map] using h

lemma extremalNumber_mono_of_no_isolated {W : Type*}
    (H : SimpleGraph W) (hH : ∀ w, ∃ z, H.Adj w z) :
    Monotone (fun n => extremalNumber n H) := by
  classical
  intro m n hmn
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG
  exact card_edges_le_extremal_of_card_le H hH G hG (by simpa using hmn)

lemma exists_geometric_between (A b n : ℕ) (hA : 0 < A) (hb : 1 < b) (hn : A ≤ n) :
    ∃ k : ℕ, A * b ^ k ≤ n ∧ n ≤ b * (A * b ^ k) := by
  let k := Nat.log b (n / A)
  refine ⟨k, ?_, ?_⟩
  · have h := Nat.pow_log_le_self b (Nat.div_pos hn hA).ne'
    have h' := (Nat.le_div_iff_mul_le hA).mp h
    simpa only [Nat.mul_comm] using h'
  · have h := Nat.lt_pow_succ_log_self hb (n / A)
    have h' := (Nat.div_lt_iff_lt_mul hA).mp h
    have heq : b ^ (Nat.log b (n / A)).succ * A = b * (A * b ^ k) := by
      dsimp [k]
      rw [pow_succ]
      ring
    exact (h'.trans_eq heq).le

lemma rpow_isBigO_of_monotone_geometric_lower {f : ℕ → ℝ} (hf : Monotone f)
    (A b : ℕ) (hA : 0 < A) (hb : 1 < b)
    (r D : ℝ) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (h : ∀ k : ℕ, ((A * b ^ k : ℕ) : ℝ) ^ r ≤ D * f (A * b ^ k)) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ r) f := by
  refine Asymptotics.IsBigO.of_bound ((b : ℝ) ^ r * D) ?_
  filter_upwards [eventually_ge_atTop A] with n hn
  obtain ⟨k, hkn, hnk⟩ := exists_geometric_between A b n hA hb hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    (n : ℝ) ^ r ≤ ((b : ℝ) * (A * b ^ k : ℕ)) ^ r := by
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnk) hr
    _ = (b : ℝ) ^ r * ((A * b ^ k : ℕ) : ℝ) ^ r :=
      Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (b : ℝ) ^ r * (D * f (A * b ^ k)) :=
      mul_le_mul_of_nonneg_left (h k) (Real.rpow_nonneg (by positivity) _)
    _ ≤ (b : ℝ) ^ r * (D * f n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf hkn) hD)
        (Real.rpow_nonneg (by positivity) _)
    _ = ((b : ℝ) ^ r * D) * f n := by ring
    _ ≤ ((b : ℝ) ^ r * D) * ‖f n‖ := by
      apply mul_le_mul_of_nonneg_left (le_abs_self (f n))
      positivity


end Erdos571
