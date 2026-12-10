import Submission.Rooted

/-! Padding and numeric interpolation between successive field orders. -/

namespace E571.Lower

/-- Pull a copy in the padded graph back to the original graph. Only the
vertices in the image of `e` have preassigned locations. Use a permutation
to extend this partial injection, also when the template has isolates. -/
theorem copy_of_padding {W W' : Type} [Fintype W] (T : Shape) (t : ℕ)
    (G : SimpleGraph W) (e : W ↪ W') (hsize : Fintype.card (T.Vert t) ≤ Fintype.card W) :
    T.Copy t (G.map e) → T.Copy t G := by
  classical
  rintro ⟨f,hf⟩
  let S := {x : T.Vert t // f x ∈ Set.range e}
  let back (x : S) : W := x.2.choose
  have hback (x : S) : e (back x) = f x.val := x.2.choose_spec
  have inj : Function.Injective back := by
    intro x y h
    exact Subtype.ext (f.injective ((hback x).symm.trans ((congrArg e h).trans (hback y))))
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hsize
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : S => j x.val) back
    (j.injective.comp Subtype.val_injective) inj
  have hfix (u : T.Vert t) (w : W) (h : e w = f u) : σ (j u) = w :=
    (hσ (⟨u,w,h⟩ : S)).trans (e.injective ((hback _).trans h.symm))
  refine ⟨j.trans σ.toEmbedding, fun i d => ?_⟩
  obtain ⟨x,y,hg,hx,hy⟩ := (SimpleGraph.map_adj ..).mp (hf i d)
  change G.Adj (σ (j _)) (σ (j _))
  rwa [hfix _ x hx, hfix _ y hy]

/-- Eventually fit a geometric field order into `n` with bounded ratio,
large enough both for specialization and for padding in the presence of isolates. -/
theorem field_order {p b : ℕ} (hp : 1 < p) (hb : 0 < b) (q₀ N : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ k : ℕ, k ≠ 0 ∧ q₀ < p^k ∧ N ≤ 2*(p^k)^b ∧
      2*(p^k)^b ≤ n ∧ n ≤ (2*p^b)*(p^k)^b := by
  let B := p^b
  have hB : 1 < B := Nat.one_lt_pow hb.ne' hp
  let M := q₀ + N + 1
  filter_upwards [Filter.eventually_ge_atTop (2 * B^M)] with n hn
  have hlow : B^M ≤ n/2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [mul_comm] using hn)
  have hpos : n/2 ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < B)) hlow).ne'
  let k := Nat.log B (n/2)
  have hMk : M ≤ k := (Nat.le_log_iff_pow_le hB hpos).mpr hlow
  have hkq : k < p^k := Nat.lt_pow_self hp
  have hq : B^k = (p^k)^b := by dsimp [B]; rw [← pow_mul, Nat.mul_comm b k, pow_mul]
  refine ⟨k, by dsimp [M] at hMk; omega, by dsimp [M] at hMk; omega, ?_, ?_, ?_⟩
  · have h1 : N ≤ p^k := by dsimp [M] at hMk; omega
    have h2 := Nat.le_self_pow hb.ne' (p^k)
    omega
  · rw [← hq, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp (Nat.pow_log_le_self B hpos)
  · have hlt : n/2 < B^(k+1) := Nat.lt_pow_succ_log_self hB _
    calc
      n ≤ B^(k+1) * 2 := ((Nat.div_lt_iff_lt_mul (by decide)).mp hlt).le
      _ = _ := by rw [pow_succ, hq]; dsimp [B]; ring

noncomputable def exponent (a b : ℕ) : ℝ := 2 - (a : ℝ) / (b : ℝ)

theorem compare_edges {a b q n D : ℕ} (hab : a ≤ b) (hb : 0 < b) (hD : 0 < D)
    (hn : n ≤ D*q^b) : ((D : ℝ)^exponent a b)⁻¹ * (n : ℝ)^exponent a b ≤
      ((q^(b+(b-a)) : ℕ) : ℝ) := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsmall : (a : ℝ)/(b : ℝ) ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hab)
  have hexp : 0 ≤ exponent a b := by unfold exponent; linarith
  have hcancel : (b : ℝ)*exponent a b = ((b+(b-a) : ℕ) : ℝ) := by
    rw [exponent, Nat.cast_add, Nat.cast_sub hab]; field_simp; ring
  apply (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hD' _)).mpr
  calc
    (n : ℝ)^exponent a b ≤ ((D : ℝ) * (q : ℝ)^b)^exponent a b :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hexp
    _ = _ := by rw [Real.mul_rpow hD'.le (by positivity), ← Real.rpow_natCast_mul (by positivity),
        hcancel, Real.rpow_natCast, Nat.cast_pow]

end E571.Lower
