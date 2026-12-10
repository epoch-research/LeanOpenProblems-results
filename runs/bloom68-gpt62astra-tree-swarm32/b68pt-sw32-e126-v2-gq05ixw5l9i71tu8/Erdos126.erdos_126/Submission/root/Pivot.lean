import Submission.Base

/-! Multiplicative triangle inequality for normalized rational heights and a pivot argument. -/

namespace Erdos126

private lemma tri_rn_mul_gcd (a b : ℕ) : rn a b * Nat.gcd a b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b)

private lemma tri_rn_pos (a b : ℕ) (ha : 0 < a) : 0 < rn a b :=
  Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)

private lemma tri_rn_le {a k b : ℕ} (ha : 0 < a) (hk : 0 < k) :
    rn a b ≤ rn a k * rn k b := by
  have cop : (rn a b).Coprime (rn b a) := by
    simpa [rn, Nat.gcd_comm b a] using
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha))
  have e : (rn a k * rn k b) * rn b a = rn a b * (rn b k * rn k a) := by
    let g := (a.gcd k * k.gcd b) * a.gcd b
    apply Nat.mul_right_cancel (m := g)
    · exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left k ha)
        (Nat.gcd_pos_of_pos_left b hk)) (Nat.gcd_pos_of_pos_left b ha)
    calc
      _ = (rn a k * a.gcd k) * (rn k b * k.gcd b) * (rn b a * a.gcd b) := by dsimp [g]; ring
      _ = a * k * b := by rw [Nat.gcd_comm a b, tri_rn_mul_gcd, tri_rn_mul_gcd, tri_rn_mul_gcd]
      _ = (rn a b * a.gcd b) * ((rn k a * a.gcd k) * (rn b k * k.gcd b)) := by
        rw [Nat.gcd_comm a k, Nat.gcd_comm k b, tri_rn_mul_gcd, tri_rn_mul_gcd, tri_rn_mul_gcd]; ring
      _ = _ := by dsimp [g]; ring
  exact Nat.le_of_dvd (Nat.mul_pos (tri_rn_pos a k ha) (tri_rn_pos k b hk))
    (cop.dvd_of_dvd_mul_right ⟨_, e⟩)

lemma ht_mul_le {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    ht a b ≤ ht a k * ht k b := by
  unfold ht
  apply max_le
  · exact (tri_rn_le ha hk).trans (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
  · rw [Nat.mul_comm]
    exact (tri_rn_le hb hk).trans (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

private lemma small_height_count {A : Finset ℕ} {x M : ℕ} (hx : 0 < x)
    (hpos : ∀ a ∈ A, 0 < a) (h : ∀ y ∈ A, ht x y ≤ M) : A.card ≤ M^2 := by
  let I := Finset.Icc 1 M
  let f := fun y => (rn x y, rn y x)
  have hm : Set.MapsTo f (A : Set ℕ) (I ×ˢ I : Finset (ℕ × ℕ)) := by
    intro y hy
    have hh := max_le_iff.mp (h y hy)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨tri_rn_pos x y hx, hh.1⟩,
      Finset.mem_Icc.mpr ⟨tri_rn_pos y x (hpos y hy), hh.2⟩⟩
  have hi : Set.InjOn f (A : Set ℕ) := by
    intro y _ z _ he
    have : rn x y = rn x z := congrArg Prod.fst he
    have hr : rn y x = rn z x := congrArg Prod.snd he
    have hg : x.gcd y = x.gcd z := by
      apply Nat.mul_left_cancel (tri_rn_pos x y hx)
      exact (tri_rn_mul_gcd x y).trans (this ▸ (tri_rn_mul_gcd x z).symm)
    calc
      y = rn y x * y.gcd x := (tri_rn_mul_gcd y x).symm
      _ = rn z x * z.gcd x := by rw [Nat.gcd_comm y, hg, Nat.gcd_comm x, hr]
      _ = z := tri_rn_mul_gcd z x
  simpa [I, Nat.card_Icc, pow_two] using Finset.card_le_card_of_injOn f hm hi

private theorem ht_diag {a : ℕ} (ha : 0 < a) : ht a a = 1 := by
  simp [ht, rn, Nat.div_self ha]

private theorem pivot_with (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hcard : 256 < A.card)
    (htri : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ht a b ≤ ht a c * ht c b)
    (hcount : ∀ a ∈ A, ∀ M : ℕ, (∀ b ∈ A, ht a b ≤ M) → A.card ≤ M ^ 2) :
    ∃ (M x : ℕ) (B : Finset ℕ), 16 ≤ M ∧ (∀ a ∈ A, ∀ b ∈ A, ht a b ≤ M) ∧
      x ∈ A ∧ B ⊆ A ∧ x ∉ B ∧ A.card ≤ 2 * B.card ∧
      (∀ y ∈ B, Real.log M / 2 ≤ Real.log (rs x y)) := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨u,v⟩, huv0, huvm⟩ := (A ×ˢ A).exists_max_image (fun z => ht z.1 z.2) (hne.product hne)
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv0
  let M := ht u v
  have hmax (a) (ha : a ∈ A) (b) (hb : b ∈ A) : ht a b ≤ M :=
    huvm (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)
  have hM2 := hcount u hu M (hmax u hu)
  have hM : 16 ≤ M := by
    by_contra! h
    have hsmall : M^2 ≤ 15^2 := Nat.pow_le_pow_left (by omega) _
    omega
  let F := fun x => A.filter (fun y => M ≤ (ht x y)^2)
  have hcov : A ⊆ F u ∪ F v := by
    intro a ha
    have hh := htri u hu v hv a ha
    have hsym : ht a v = ht v a := max_comm _ _
    change M ≤ ht u a * ht a v at hh
    rw [hsym] at hh
    simp only [F, Finset.mem_union, Finset.mem_filter, ha, true_and]
    rcases le_total (ht u a) (ht v a) with h | h
    · exact Or.inr (hh.trans (by simpa [pow_two] using Nat.mul_le_mul h (le_refl (ht v a))))
    · exact Or.inl (hh.trans (by simpa [pow_two] using Nat.mul_le_mul (le_refl (ht u a)) h))
  have htot := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  obtain ⟨x, hx, hF⟩ : ∃ x ∈ A, A.card ≤ 2 * (F x).card := by
    rcases le_total (F u).card (F v).card with h | h
    · exact ⟨v, hv, by omega⟩
    · exact ⟨u, hu, by omega⟩
  refine ⟨M, x, F x, hM, hmax, hx, Finset.filter_subset _ _, ?_, hF, ?_⟩
  · intro hx'
    have hh := (Finset.mem_filter.mp hx').2
    rw [ht_diag (hpos x hx)] at hh
    omega
  · intro y hy
    have hh : M ≤ (ht x y)^2 := (Finset.mem_filter.mp hy).2
    have hxr : ht x y ≤ rs x y := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hs : (M : ℝ) ≤ (rs x y : ℝ)^2 := by exact_mod_cast hh.trans (Nat.pow_le_pow_left hxr _)
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hs
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith

/-- A large set has a pivot whose normalized sums are large against at least half its points. -/
theorem get_pivot (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hcard : 256 < A.card) :
    ∃ (M x : ℕ) (B : Finset ℕ), 16 ≤ M ∧ (∀ a ∈ A, ∀ b ∈ A, ht a b ≤ M) ∧
      x ∈ A ∧ B ⊆ A ∧ x ∉ B ∧ A.card ≤ 2 * B.card ∧
      (∀ y ∈ B, Real.log M / 2 ≤ Real.log (rs x y)) :=
  pivot_with A hpos hcard
    (fun a ha b hb c hc => ht_mul_le (hpos a ha) (hpos b hb) (hpos c hc))
    (fun a ha _ h => small_height_count (hpos a ha) hpos h)

end Erdos126
