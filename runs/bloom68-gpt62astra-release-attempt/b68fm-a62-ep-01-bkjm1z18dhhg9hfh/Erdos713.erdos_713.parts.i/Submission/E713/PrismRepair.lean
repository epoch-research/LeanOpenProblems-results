import Submission.E713.PRPQuotient

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Quantitative permutation repair

See `exists_repair` for the stand-alone theorem on a nonempty finset `S`.
For access to the constructed group, build `H : Hyp D S δ` with
`Hyp.of_partial` and use `H.K`, `H.label`, `H.label_mul`, `H.card_lower`,
and `H.card_upper`. Nonemptiness is necessary for the cardinal upper bound.
There is no positivity assumption on `δ`; zero error is included.
-/

namespace Erdos713Partial.Prism.Repair

universe u
variable {P : Type u} [Group P] {D : BiDist P} {S : Finset P} {δ : ℝ}

/-- Normalized Hamming pseudo-distance on permutations. The `rate` convention also
works on an empty carrier; only the finite set of translations `S` must be nonempty. -/
noncomputable def hamming (V : Type u) [Finite V] : BiDist (Equiv.Perm V) where
  d σ τ := rate (fun v ↦ σ v ≠ τ v)
  refl σ := by simp
  symm σ τ := rate_congr (fun _ ↦ ne_comm)
  tri σ τ υ := by
    refine le_trans (rate_mono (q := fun v ↦ σ v ≠ τ v ∨ τ v ≠ υ v) ?_) (rate_or_le _ _)
    intro v h
    by_cases he : σ v = τ v
    · exact Or.inr (fun ht ↦ h (he.trans ht))
    · exact Or.inl he
  left σ τ υ := rate_congr (fun v ↦ by simp only [Equiv.Perm.mul_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq])
  right σ τ υ := rate_comp_equiv σ (fun v ↦ τ v ≠ υ v)

@[simp] theorem hamming_d {V : Type u} [Finite V] (σ τ : Equiv.Perm V) :
    (hamming V).d σ τ = rate (fun v ↦ σ v ≠ τ v) := rfl

namespace Hyp

theorem of_partial (hS : S.Nonempty) (hδ : δ < 1/200)
    (sep : ∀ x y : S, x ≠ y → 1-δ ≤ D.d (x:P) (y:P))
    (rows : ∀ x : S, PartialMatch D S (x:P) δ) : Hyp D S δ :=
  ⟨hS,hδ,sep,fun x ↦ (rows x).matched hS⟩

variable (H : Hyp D S δ)

theorem card_lower : S.card ≤ Nat.card H.K := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective H.label H.label.injective

private theorem repr_match (k : H.K) : Matched D S (H.repr k : P) (2*δ) := by
  simpa using H.match_word (word_diff (H.repr k))

/-- Pack the matches of one difference representative per class into `S × S`.
A common pair puts the two representatives at distance at most `4δ`. -/
theorem card_upper : (Nat.card H.K : ℝ) ≤ (S.card : ℝ) / (1-2*δ) := by
  classical
  let σ (k : H.K) : Equiv.Perm ↥S := (H.repr_match k).choose
  let good (z : H.K × ↥S) := D.d ((H.repr z.1 : P) * (z.2:P)) (σ z.1 z.2 : P) ≤ 2*δ
  let pack (z : Subtype good) : ↥S × ↥S := (z.val.2, σ z.val.1 z.val.2)
  have hinj : Function.Injective pack := by
    rintro ⟨⟨k,b⟩,hb⟩ ⟨⟨l,c⟩,hc⟩ heq
    have hin : b = c := congrArg (fun t : ↥S × ↥S ↦ t.1) heq
    subst c
    have hout : σ k b = σ l b := congrArg (fun t : ↥S × ↥S ↦ t.2) heq
    change D.d ((H.repr k : P)*(b:P)) (σ k b : P) ≤ 2*δ at hb
    change D.d ((H.repr l : P)*(b:P)) (σ l b : P) ≤ 2*δ at hc
    rw [hout] at hb
    have hd := D.via_center hb hc
    rw [D.right] at hd
    have hkl : k = l := (H.class_repr k).symm.trans <|
      (H.class_eq.mpr (by linarith [H.small])).trans (H.class_repr l)
    subst l; rfl
  have hn : Nat.card ↥S = S.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S)
  have hcount : (∑ k : H.K, num (fun b : S ↦ good (k,b))) ≤ S.card * S.card := by
    have h := Nat.card_le_card_of_injective pack hinj
    change num good ≤ Nat.card (↥S × ↥S) at h
    rwa [num_prod, Nat.card_prod, hn] at h
  have hpos : (0:ℝ) < S.card := by exact_mod_cast H.nonempty.card_pos
  have hrow (k : H.K) : (1-2*δ) * (S.card : ℝ) ≤ (num (fun b : S ↦ good (k,b)) : ℝ) := by
    have h := (H.repr_match k).choose_spec
    change 1-2*δ ≤ (num (fun b : S ↦ good (k,b)) : ℝ) / (Nat.card ↥S : ℝ) at h
    rw [hn] at h
    exact (le_div_iff₀ hpos).mp h
  have hsum : (Nat.card H.K : ℝ) * ((1-2*δ) * (S.card : ℝ)) ≤ (S.card : ℝ) * S.card := calc
    _ = ∑ _k : H.K, (1-2*δ) * (S.card : ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ k : H.K, (num (fun b : S ↦ good (k,b)) : ℝ) := Finset.sum_le_sum fun k _ ↦ hrow k
    _ ≤ _ := by exact_mod_cast hcount
  apply (le_div_iff₀ (by linarith [H.small] : 0 < 1-2*δ)).mpr
  exact le_of_mul_le_mul_right (by rwa [mul_assoc]) hpos

end Hyp

/-- A finite nonempty separated set of approximate translations repairs to an
actual finite group. All close products are preserved, not just those chosen
in the matchings. The ambient group may be infinite and noncommutative. -/
theorem exists_repair (D : BiDist P) (S : Finset P) (δ : ℝ)
    (hS : S.Nonempty) (hδ : δ < 1/200)
    (sep : ∀ x y : S, x ≠ y → 1-δ ≤ D.d (x:P) (y:P))
    (rows : ∀ x : S, PartialMatch D S (x:P) δ) :
    ∃ (K : Type u) (_ : Group K) (_ : Fintype K) (φ : ↥S ↪ K),
      S.card ≤ Nat.card K ∧ (Nat.card K : ℝ) ≤ (S.card : ℝ)/(1-2*δ) ∧
      ∀ p q r : S, D.d ((p:P)*(q:P)) (r:P) ≤ δ → φ p * φ q = φ r := by
  let H := Hyp.of_partial hS hδ sep rows
  exact ⟨H.K, H.groupK, H.fintypeK, H.label, H.card_lower, H.card_upper, H.label_mul⟩

end Erdos713Partial.Prism.Repair
