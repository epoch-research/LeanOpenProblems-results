import Submission.Parts.Pattern

namespace ET

/-- The initial template has one root and one internal vertex. All its powers are stars. -/
def seed : Pat where
  R := Unit
  A := Unit
  E := Unit
  ep _ i := if i then .inr () else .inl ()
  col := Sum.elim (fun _ => false) (fun _ => true)
  ec _ i := by cases i <;> rfl
  simple _ _ _ := Subsingleton.elim ..
  priv _ := ⟨true, (), rfl⟩

lemma seed_upper : seed.Upper 0 := by
  classical
  intro t ht
  refine ⟨t, by exact_mod_cast ht, ?_⟩
  intro V _ G _ c proper h
  have he : t * Fintype.card V < G.edgeFinset.card := by
    simp only [add_zero, Real.rpow_one] at h
    exact_mod_cast h
  obtain ⟨v, hv⟩ : ∃ v, t ≤ G.degree v := by
    by_contra! hall
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => (hall v).le)
    simp only [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hs
    rw [Nat.mul_comm] at he
    omega
  obtain ⟨g⟩ : Nonempty ((Fin t) ↪ (G.neighborFinset v : Type)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe, G.card_neighborFinset_eq_degree] using hv)
  have ha (i) : G.Adj v (g i).val := (G.mem_neighborFinset _ _).mp (g i).property
  let f : seed.PV t → V := Sum.elim (fun _ => v) (fun p => (g p.2).val)
  have inj : Function.Injective f := by
    rintro (a|⟨a,i⟩) (b|⟨b,j⟩) eq
    · congr 1
    · exact ((ha j).ne eq).elim
    · exact ((ha i).ne eq.symm).elim
    · have hh : i = j := g.injective (Subtype.ext eq)
      exact congrArg Sum.inr (Prod.ext (Subsingleton.elim (α := Unit) a b) hh)
  refine ⟨⟨f, inj⟩, c v, ?_, ?_⟩
  · rintro (a|⟨a,i⟩)
    · change c v = (false ^^ c v)
      simp
    · change c (g i).val = (true ^^ c v)
      have hn := proper (ha i)
      cases h : c v <;> cases h' : c (g i).val <;> simp_all
  · intro i e
    exact ha i

/-- Negative continued fractions, written so that the induction descends in the
numerator. The digit `k` is the number of path-internal vertices in an expansion. -/
theorem generate_rational (S : ℝ → Prop) (hz : S 0)
    (hstep : ∀ (x : ℝ) (k : ℕ), 0 ≤ x → x < 1 → S x → S (((k : ℝ)+2-x)⁻¹))
    (p q : ℕ) (hpq : p < q) : S ((p : ℝ) / (q : ℝ)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    rcases p.eq_zero_or_pos with rfl | hp
    · simpa using hz
    let m := (q-1)/p
    let k := m-1
    let r := p*(m+1)-q
    have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by simp; omega)
    have htop : q ≤ p*(m+1) := by have := Nat.lt_mul_div_succ (q-1) hp; dsimp [m]; omega
    have hbot : p*m ≤ q-1 := Nat.mul_div_le (q-1) p
    have hr : r < p := by dsimp [r]; rw [Nat.mul_succ]; omega
    have heq : q + r = p*(k+2) := by
      have hk : k+2=m+1 := by dsimp [k]; omega
      rw [hk]; dsimp only [r]; omega
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    have hx : (r : ℝ) / p < 1 := (div_lt_one hp').mpr (by exact_mod_cast hr)
    have H := hstep ((r : ℝ) / p) k (by positivity) hx (ih r hr p hr)
    have hreal : (q : ℝ) + r = (p : ℝ)*((k : ℝ)+2) := by exact_mod_cast heq
    have he : (k : ℝ)+2-(r : ℝ)/p = (q : ℝ)/p := by
      field_simp; linarith
    rwa [he, inv_div] at H

end ET
