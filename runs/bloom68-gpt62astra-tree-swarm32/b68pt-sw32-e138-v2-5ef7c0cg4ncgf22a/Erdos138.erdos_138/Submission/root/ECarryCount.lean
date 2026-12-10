import FormalConjecturesUtil

/-! Polynomially many carry words occur along `k` successive multiples with a fixed offset. -/
namespace E138

private def midpoints (T : Finset ℚ) : Finset ℚ :=
  (T ×ˢ T).image fun z => (z.1 + z.2) / 2

/-- Round a slope to one of finitely many values without changing its comparisons with any
threshold in a prescribed finite set. -/
private theorem round_slope {T : Finset ℚ} (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ y ∈ midpoints T, ∀ q ∈ T, (q ≤ x ↔ q ≤ y) ∧ (x ≤ q ↔ y ≤ q) := by
  classical
  by_cases hx : x ∈ T
  · refine ⟨x, Finset.mem_image.mpr ⟨(x,x), Finset.mem_product.mpr ⟨hx,hx⟩, ?_⟩, by simp⟩
    change (x + x) / 2 = x
    ring
  let A := T.filter (· ≤ x)
  let B := T.filter (x ≤ ·)
  have ha : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, hx0⟩⟩
  have hb : B.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1, hx1⟩⟩
  let l := A.max' ha
  let u := B.min' hb
  have hl : l ∈ A := Finset.max'_mem _ _
  have hu : u ∈ B := Finset.min'_mem _ _
  obtain ⟨hlt, hlx⟩ := Finset.mem_filter.mp hl
  obtain ⟨hut, hxu⟩ := Finset.mem_filter.mp hu
  have hlu : l < u := (lt_of_le_of_ne hlx (by intro e; exact hx (e ▸ hlt))).trans_le hxu
  refine ⟨(l + u)/2, Finset.mem_image.mpr ⟨(l,u), Finset.mem_product.mpr ⟨hlt,hut⟩, rfl⟩, ?_⟩
  intro q hq
  by_cases hqx : q ≤ x
  · have hql : q ≤ l := Finset.le_max' A _ (Finset.mem_filter.mpr ⟨hq,hqx⟩)
    have : q < x := lt_of_le_of_ne hqx (by intro e; exact hx (e ▸ hq))
    constructor <;> constructor <;> intro h <;> linarith
  · have hxu' : x < q := lt_of_not_ge hqx
    have huq : u ≤ q := Finset.min'_le B _ (Finset.mem_filter.mpr ⟨hq,hxu'.le⟩)
    constructor <;> constructor <;> intro h <;> linarith

private theorem preserve_affine {x y b u s : ℚ}
    (hc : ((s-b)/u ≤ x ↔ (s-b)/u ≤ y) ∧ (x ≤ (s-b)/u ↔ y ≤ (s-b)/u)) :
    (s ≤ b + u*x ↔ s ≤ b + u*y) ∧ (b + u*x < s ↔ b + u*y < s) := by
  have hh : s ≤ b+u*x ↔ s ≤ b+u*y := by
    rcases lt_trichotomy 0 u with h|h|h
    · have := hc.1
      rw [div_le_iff₀ h, div_le_iff₀ h] at this
      constructor <;> intro h1
      · have hh := this.mp (by linarith)
        linarith
      · have hh := this.mpr (by linarith)
        linarith
    · simp [← h]
    · have := hc.2
      rw [le_div_iff_of_neg h, le_div_iff_of_neg h] at this
      constructor <;> intro h1
      · have hh := this.mp (by linarith)
        linarith
      · have hh := this.mpr (by linarith)
        linarith
  exact ⟨hh, by simpa only [not_le] using not_congr hh⟩

/-- The offset can be eliminated by anchoring where the remainder is smallest. All remaining
comparisons of the slope have thresholds given by ratios of differences of bounded integers. -/
theorem carry_patterns (k : ℕ) (hk : 3 ≤ k) :
    ∃ S : Finset (Fin k → ℕ), S.card ≤ (k+1)^24 ∧
    ∀ P a d : ℕ, 0 < P → a < P → d < P → (fun t : Fin k => (a+t.val*d)/P) ∈ S := by
  classical
  let K := k+2
  let Pt := (Fin K × Fin K) × (Fin K × Fin K)
  let evalPt := fun z : Pt => (((z.1.1 : ℕ):ℚ) - (z.1.2:ℕ)) /
    (((z.2.1:ℕ):ℚ) - (z.2.2:ℕ))
  let T₀ := (Finset.univ : Finset Pt).image evalPt
  let T := insert 0 (insert 1 T₀)
  let D := ((Finset.univ : Finset (Fin k × Fin K)) ×ˢ midpoints T)
  let dec := fun z : (Fin k × Fin K) × ℚ => fun t : Fin k =>
    ⌊((z.1.2:ℕ):ℚ) + (((t:ℕ):ℚ) - (z.1.1:ℕ)) * z.2⌋₊
  refine ⟨D.image dec, ?_, ?_⟩
  · have ht0 : T₀.card ≤ K^4 := by
      calc
        _ ≤ (Finset.univ : Finset Pt).card := Finset.card_image_le
        _ = K^4 := by simp [Pt]; ring
    have ht : T.card ≤ K^5 := by
      have h₁ := Finset.card_insert_le (1:ℚ) T₀
      have h₀ := Finset.card_insert_le (0:ℚ) (insert 1 T₀)
      change (insert 0 (insert 1 T₀)).card ≤ K^5
      have hK : 2 ≤ K := by dsimp [K]; omega
      have hpow : 2 ≤ K^4 := le_trans hK (Nat.le_self_pow (by decide) K)
      nlinarith [Nat.mul_le_mul_right (K^4) hK, pow_succ K 4]
    have hm : (midpoints T).card ≤ K^5 * K^5 := by
      calc
        _ ≤ (T ×ˢ T).card := Finset.card_image_le
        _ = T.card * T.card := Finset.card_product _ _
        _ ≤ _ := Nat.mul_le_mul ht ht
    calc
      _ ≤ D.card := Finset.card_image_le
      _ = (k*K) * (midpoints T).card := by simp [D]
      _ ≤ (K*K)*(K^5*K^5) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by dsimp [K]; omega)) hm
      _ = K^12 := by ring
      _ ≤ ((k+1)^2)^12 := Nat.pow_le_pow_left (by dsimp [K]; nlinarith) _
      _ = (k+1)^24 := by ring
  · intro P a d hp ha hd
    let w := fun t : Fin k => (a+t.val*d)/P
    let r := fun t : Fin k => (a+t.val*d)%P
    have hw (t : Fin k) : w t ≤ t.val := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      have := Nat.mul_le_mul_left t.val hd.le
      nlinarith
    obtain ⟨i,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) r
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hmin' (t : Fin k) := hmin t (Finset.mem_univ _)
    let x : ℚ := (d:ℚ)/P
    have hP : (0:ℚ) < P := by exact_mod_cast hp
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by
      dsimp [x]; rw [div_le_one hP]; exact_mod_cast hd.le
    obtain ⟨y,hy,hcomp⟩ := round_slope (T := T) (by simp [T]) (by simp [T]) hx0 hx1
    have hpoint (s : ℕ) (hs : s < K) (t : Fin k) :
        (((s:ℚ) - (w i:ℕ)) / ((t.val:ℚ) - i.val)) ∈ T := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨((⟨s,hs⟩,⟨w i,?_⟩),(⟨t.val,?_⟩,⟨i.val,?_⟩)),Finset.mem_univ _, rfl⟩ <;>
        dsimp [K] <;> have := hw i <;> have := i.isLt <;> have := t.isLt <;> omega
    have eqn (t : Fin k) :
        (P:ℚ) * (w t:ℕ) + (r t:ℕ) = (a:ℚ) + t.val * d := by
      exact_mod_cast Nat.div_add_mod (a+t.val*d) P
    refine Finset.mem_image.mpr ⟨((i,⟨w i,by dsimp [K]; have := hw i; have := i.isLt; omega⟩),y),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩, ?_⟩
    funext t
    have hrt : (r t : ℚ) < P := by exact_mod_cast Nat.mod_lt (a+t.val*d) hp
    have hri : (r i : ℚ) ≤ r t := by exact_mod_cast hmin' t
    have hzero : (0:ℚ) ≤ r i := by positivity
    have heq : ((w i:ℚ) + ((t.val:ℚ)- i.val)*x)*P = P*(w t:ℚ) + (r t:ℚ) - (r i:ℚ) := by
      dsimp [x]; field_simp; nlinarith [eqn i,eqn t]
    have hlow : (w t:ℚ) ≤ (w i:ℚ) + ((t.val:ℚ)- i.val)*x := by
      apply (le_of_mul_le_mul_right _ hP)
      nlinarith [heq]
    have hhi : (w i:ℚ) + ((t.val:ℚ)- i.val)*x < (w t:ℚ)+1 := by
      apply (lt_of_mul_lt_mul_right _ hP.le)
      nlinarith [heq]
    have low := (preserve_affine (hcomp _ (hpoint (w t) (by dsimp [K]; have := hw t; have := t.isLt; omega) t))).1.mp hlow
    have hp' := preserve_affine (hcomp _ (hpoint (w t + 1) (by dsimp [K]; have := hw t; have := t.isLt; omega) t))
    push_cast at hp'
    have high := hp'.2.mp hhi
    exact Nat.floor_eq_on_Ico (w t) _ ⟨low, high⟩

end E138
