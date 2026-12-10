import Mathlib

namespace T571.Lower

open SimpleGraph Filter

/-- Adding isolated vertices preserves freeness once the old vertex set is
large enough to accommodate all vertices of the forbidden graph. This last
condition matters when the forbidden graph itself has isolated vertices. -/
private theorem free_map_of_card_le {W V Z : Type} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : H.Free G)
    (hw : Fintype.card W ≤ Fintype.card V) (ι : V ↪ Z) : H.Free (G.map ι) := by
  classical
  rintro ⟨g⟩
  obtain ⟨base⟩ : Nonempty (W ↪ V) := Function.Embedding.nonempty_of_card_le hw
  let S := {w : W // g w ∈ Set.range ι}
  have hlift (w : S) : ∃ x : V, ι x = g w := w.property
  choose d hd using hlift
  have hdinj : Function.Injective d := by
    intro i j hij
    exact Subtype.ext (g.injective ((hd i).symm.trans ((congrArg ι hij).trans (hd j))))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun w : S ↦ base w) d
    (base.injective.comp Subtype.val_injective) hdinj
  have hσ' {w : W} {x : V} (hx : ι x = g w) : σ (base w) = x := by
    let s : S := ⟨w, ⟨x, hx⟩⟩
    exact (hσ s).trans (ι.injective ((hd s).trans hx.symm))
  apply h
  refine ⟨⟨⟨fun w ↦ σ (base w), ?_⟩, σ.injective.comp base.injective⟩⟩
  intro w w' hadj
  obtain ⟨x,y,hxy,hx,hy⟩ := (map_adj ι G _ _).mp (g.toHom.map_adj hadj)
  exact (hσ' hx).symm ▸ (hσ' hy).symm ▸ hxy

/-- A free host on at most `n` vertices witnesses the same lower edge bound at `n`
by embedding it in `Fin n` and leaving the extra vertices isolated. -/
theorem edges_le_extremal_padded {V W : Type} [Fintype V] [Fintype W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : H.Free G) (hw : Fintype.card W ≤ Fintype.card V) (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  classical
  obtain ⟨ι⟩ : Nonempty (V ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  simpa using card_edgeFinset_le_extremalNumber (free_map_of_card_le h hw ι)

/-- Bracket `n` between consecutive host sizes, with field order at least `M`. -/
private theorem eventually_field_size (b M : ℕ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∃ i : ℕ, 0 < i ∧ M ≤ 2^i ∧ 2*(2^i)^b ≤ n ∧
      n ≤ (2*2^b)*(2^i)^b := by
  let base := (2 : ℕ)^b
  have hbase : 1 < base := (by decide : 1 < 2).trans_le (Nat.le_self_pow hb.ne' 2)
  apply eventually_atTop.mpr
  refine ⟨2*base^(M+1), fun n hn ↦ ?_⟩
  have hstart : base^(M+1) ≤ n/2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  obtain ⟨i,hlo,hhi⟩ := exists_nat_pow_near ((Nat.one_le_pow _ _ hbase.pos).trans hstart) hbase
  have hMi := (Nat.pow_lt_pow_iff_right hbase).mp (hstart.trans_lt hhi)
  have hq : i < 2^i := Nat.lt_two_pow_self
  have he : base^i = (2^i)^b := by simp [base, ← pow_mul, Nat.mul_comm]
  have hlow := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hlo
  refine ⟨i, by omega, by omega, by simpa [he, mul_comm] using hlow, ?_⟩
  calc n ≤ base^(i+1)*2 := ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hhi).le
       _ = (2*2^b)*(2^i)^b := by rw [pow_succ, he]; dsimp [base]; ring

/-- Convert the dyadic host lower bounds to the real-power asymptotic statement. -/
theorem bigO_of_dyadic {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) (M : ℕ) (E : ℕ → ℕ)
    (he : ∀ i : ℕ, 0 < i → M ≤ 2^i → ∀ n : ℕ, 2*(2^i)^b ≤ n →
      (2^i)^(2*b-a) ≤ E n) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ)/b))
      (fun n : ℕ ↦ (E n : ℝ)) := by
  let A : ℕ := 2*2^b
  let d : ℝ := 2 - (a : ℝ)/b
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd : 0 ≤ d := by
    have := (div_le_one hb').mpr (show (a : ℝ) ≤ b by exact_mod_cast hab)
    dsimp [d]; linarith
  have hexp : (b : ℝ)*d = ((2*b-a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show a ≤ 2*b by omega), Nat.cast_mul, Nat.cast_ofNat]
    dsimp [d]
    field_simp
  apply Asymptotics.IsBigO.of_bound ((A : ℝ)^d)
  filter_upwards [eventually_field_size b M hb] with n hn
  obtain ⟨i, hi, hMi, hlow, hupper⟩ := hn
  let q : ℕ := 2^i
  have hn' : (n : ℝ) ≤ (A : ℝ)*(q : ℝ)^b := by exact_mod_cast hupper
  have he' : (q : ℝ)^(2*b-a) ≤ (E n : ℝ) := by exact_mod_cast he i hi hMi n hlow
  change ‖(n : ℝ)^d‖ ≤ (A : ℝ)^d * ‖(E n : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg (by positivity)]
  calc (n : ℝ)^d ≤ ((A : ℝ)*(q : ℝ)^b)^d := Real.rpow_le_rpow (by positivity) hn' hd
       _ = (A : ℝ)^d * (q : ℝ)^(2*b-a) := by
           rw [Real.mul_rpow (by positivity) (by positivity),
             ← Real.rpow_natCast_mul (by positivity), hexp, Real.rpow_natCast]
       _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)

end T571.Lower
