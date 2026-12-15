import Submission.Stage

/-! # Calculus of small lists on the circle

Addition combines lists by sumsets. Variable integer dilations need no cardinality
loss; in the other direction we take *all* roots, with no loss of precision.
For flat functions a dense set of arguments suffices, by Ruzsa covering.
-/

noncomputable section
open Filter Finset
open scoped Pointwise
namespace E773

namespace Tor

/-- Divide a representative of least absolute value, rather than an arbitrary lift. -/
theorem exists_small_root {k : ℤ} (hk : k ≠ 0) (a : Tor) :
    ∃ u : Tor, k • u = a ∧ ‖u‖ ≤ ‖a‖ / |(k : ℝ)| := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  have h0 : (((round x : ℤ) : ℝ) : Tor) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round x, by rw [zsmul_eq_mul, mul_one]⟩
  let u := (x - round x) / (k : ℝ)
  refine ⟨(u : Tor), ?_, ?_⟩
  · rw [← AddCircle.coe_zsmul, zsmul_eq_mul, show (k : ℝ) * u = x - round x from
      mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk), AddCircle.coe_sub, h0, sub_zero]
  · change ‖(u : Tor)‖ ≤ ‖(x : Tor)‖ / _
    rw [UnitAddCircle.norm_eq (x := x), ← abs_div, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm

/-- The root closest to a prescribed point costs at most the defect divided by `|k|`. -/
theorem exists_close_root {k : ℤ} (hk : k ≠ 0) (a x : Tor) :
    ∃ y : Tor, k • y = a ∧ ‖x - y‖ ≤ ‖k • x - a‖ / |(k : ℝ)| := by
  obtain ⟨u, hu, hnorm⟩ := exists_small_root hk (k • x - a)
  exact ⟨x-u, by rw [smul_sub, hu, sub_sub_cancel], by rwa [sub_sub_cancel]⟩

/-- Each fibre of multiplication by `k` is a translate of its `|k|`-element kernel. -/
theorem root_list {k : ℤ} (hk : k ≠ 0) (A : Finset Tor) :
    ∃ C : Finset Tor, C.card ≤ A.card * k.natAbs ∧ ∀ y : Tor, k • y ∈ A → y ∈ C := by
  let r (a : Tor) (m : ℕ) := (((m : ℝ) / k.natAbs * 1 : ℝ) : Tor) + DivisibleBy.div a k
  refine ⟨image₂ r A (range k.natAbs), ?_, ?_⟩
  · simpa only [card_range] using card_image₂_le r A (range k.natAbs)
  intro y hy
  have hz : k.natAbs • (y - DivisibleBy.div (k • y) k) = 0 := by
    rw [← natCast_zsmul, Int.natCast_natAbs, abs_zsmul_eq_zero, smul_sub,
      DivisibleBy.div_cancel _ hk, sub_self]
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (Int.natAbs_pos.mpr hk)).mp hz
  exact mem_image₂.mpr ⟨_, hy, m, mem_range.mpr hm, eq_sub_iff_add_eq.mp he⟩

end Tor

variable [Scale]

namespace Mild

variable {α β γ : Type*} {A : ℕ → Finset α} {C : ℕ → Finset β}

theorem sz_image [DecidableEq β] (h : Mild (sz A)) (f : ℕ → α → β) :
    Mild (sz fun i => (A i).image (f i)) :=
  h.mono (sz_nonneg _) <| vn_le.mpr <| .of_forall fun _ => card_image_le

theorem sz_image₂ [DecidableEq γ] (ha : Mild (sz A)) (hc : Mild (sz C))
    (f : ℕ → α → β → γ) : Mild (sz fun i => image₂ (f i) (A i) (C i)) := by
  apply (ha.mul hc).mono (sz_nonneg _)
  rw [sz, sz, sz, ← vn_mul]
  exact vn_le.mpr <| .of_forall fun _ => card_image₂_le _ _ _

theorem sz_add [DecidableEq α] [Add α] {B : ℕ → Finset α} (ha : Mild (sz A)) (hb : Mild (sz B)) :
    Mild (sz fun i => A i + B i) := ha.sz_image₂ hb fun _ => (· + ·)

theorem sz_singleton (a : ℕ → α) : Mild (sz fun i => ({a i} : Finset α)) := by
  simpa only [sz, card_singleton, vn, Nat.cast_one] using (show Mild (rc 1) from mild_one)

end Mild

variable {F G : TF} {E D : H} {s t : Dom} {k : ℕ → ℤ}

namespace Listed

theorem mono (h : Listed E s F) (hE : E ≪ₛ D) : Listed D s F := by
  obtain ⟨B, A, hB, hA, h⟩ := h
  exact ⟨B, A, hB.trans hE, hA, h⟩

/-- Exact lists work at every scale, including zero. -/
theorem of_zero (h : Listed 0 s F) : Listed E s F :=
  h.mono ⟨0, mild_zero, by rw [abs_zero, zero_mul]⟩

theorem congr (h : Listed E s F) (he : ∀ᶠ i in U, ∀ x ∈ s i, F i x = G i x) :
    Listed E s G := by
  obtain ⟨B, A, hB, hA, h⟩ := h
  refine ⟨B, A, hB, hA, ?_⟩
  filter_upwards [h, he] with i hi hei x hx
  rw [← hei x hx]
  exact hi x hx

/-- Pull back along any family of maps into the listed set of arguments. -/
theorem comp (h : Listed E s F) (x : ℕ → ℤ → ℤ)
    (hx : ∀ᶠ i in U, ∀ a ∈ t i, x i a ∈ s i) : Listed E t (fun i a => F i (x i a)) := by
  obtain ⟨B, A, hB, hA, h⟩ := h
  refine ⟨B, A, hB, hA, ?_⟩
  filter_upwards [h, hx] with i hi hxi a ha
  exact hi _ (hxi a ha)

theorem subset (h : Listed E s F) (ht : ∀ᶠ i in U, t i ⊆ s i) : Listed E t F :=
  h.comp (fun _ a => a) (ht.mono fun _ hi _ ha => hi ha)

theorem of_mem {A : ℕ → Finset Tor} (hA : Mild (sz A))
    (h : ∀ᶠ i in U, ∀ x ∈ s i, F i x ∈ A i) : Listed E s F := by
  apply of_zero
  exact ⟨fun _ => 0, A, SLe.refl 0, hA, h.mono fun i hi x hx => ⟨_, hi x hx, by simp⟩⟩

theorem const (a : ℕ → Tor) : Listed E s (fun i _ => a i) :=
  of_mem (Mild.sz_singleton a) (.of_forall fun _ _ _ => mem_singleton_self _)

theorem zero : Listed E s 0 := const (fun _ => 0)

theorem of_mild (hs : Mild (sz s)) : Listed E s F :=
  of_mem (hs.sz_image F) (.of_forall fun _ _ hx => mem_image_of_mem _ hx)

theorem add (h : Listed E s F) (g : Listed E s G) : Listed E s (F + G) := by
  obtain ⟨B, A, hB, hA, h⟩ := h
  obtain ⟨B', A', hB', hA', g⟩ := g
  refine ⟨fun i => B i + B' i, fun i => A i + A' i, hB.add hB', hA.sz_add hA', ?_⟩
  filter_upwards [h, g] with i hi gi x hx
  obtain ⟨a, ha, hea⟩ := hi x hx
  obtain ⟨a', ha', hea'⟩ := gi x hx
  refine ⟨a + a', mem_add.mpr ⟨_, ha, _, ha', rfl⟩, ?_⟩
  rw [Pi.add_apply, Pi.add_apply, ← sub_add_sub_comm]
  exact (norm_add_le _ _).trans (add_le_add hea hea')

theorem neg (h : Listed E s F) : Listed E s (-F) := by
  obtain ⟨B, A, hB, hA, h⟩ := h
  refine ⟨B, _, hB, hA.sz_image (fun _ a => -a), ?_⟩
  filter_upwards [h] with i hi x hx
  obtain ⟨a, ha, hea⟩ := hi x hx
  refine ⟨-a, mem_image_of_mem _ ha, ?_⟩
  rwa [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

theorem sub (h : Listed E s F) (g : Listed E s G) : Listed E s (F - G) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type*} {S : Finset ι} {f : ι → TF}
    (h : ∀ j ∈ S, Listed E s (f j)) : Listed E s (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A dilation of the output costs only a bound for its multiplier, not extra centres. -/
theorem smul (h : Listed E s F) (hk : vz k ≪ₛ D) : Listed (D * E) s (k • F) := by
  obtain ⟨B, A, hB, hA, h⟩ := h
  refine ⟨fun i => |(k i : ℝ)| * B i, _, hk.abs.mul hB, hA.sz_image (fun i a => k i • a), ?_⟩
  filter_upwards [h] with i hi x hx
  obtain ⟨a, ha, hea⟩ := hi x hx
  refine ⟨k i • a, mem_image_of_mem _ ha, ?_⟩
  change ‖k i • F i x - k i • a‖ ≤ _
  rw [← smul_sub]
  exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left hea (norm_nonneg _))

theorem smul_vz (h : Listed E s F) (k : ℕ → ℤ) : Listed (vz k * E) s (k • F) :=
  h.smul (SLe.refl _)

theorem smul_mild (h : Listed E s F) (hk : Mild (vz k)) : Listed E s (k • F) := by
  simpa only [one_mul] using h.smul hk.sle

theorem smul_zero (h : Listed 0 s F) (k : ℕ → ℤ) : Listed 0 s (k • F) := by
  simpa only [mul_zero] using h.smul_vz k

/-- Clear any moderate, eventually nonzero integer multiplier without increasing the error. -/
theorem of_smul (h : Listed E s (k • F)) (hk : ∀ᶠ i in U, k i ≠ 0) (hm : Mild (vz k)) :
    Listed E s F := by
  obtain ⟨B, A, hB, hA, h⟩ := h
  obtain ⟨C, hC⟩ := ev_ex.mp (hk.mono fun i hi => Tor.root_list hi (A i))
  refine ⟨B, C, hB, ?_, ?_⟩
  · have he : vn (fun i => (k i).natAbs) = |vz k| := by
      to_ev
      exact .of_forall fun i => by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    apply (hA.mul hm.abs).mono (sz_nonneg _)
    rw [← he, sz, sz, ← vn_mul]
    exact vn_le.mpr <| hC.mono fun _ hi => hi.1
  filter_upwards [h, hk, hC] with i hi hki hCi x hx
  obtain ⟨a, ha, hea⟩ := hi x hx
  obtain ⟨y, hy, he⟩ := Tor.exists_close_root hki a (F i x)
  have h1 : 1 ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hki
  exact ⟨y, hCi.2 y (hy.symm ▸ ha), he.trans ((div_le_self (norm_nonneg _) h1).trans hea)⟩

end Listed

namespace Flat

theorem add (h : Flat F) (g : Flat G) : Flat (F + G) := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨C, hC, g⟩ := g
  refine ⟨_, hA.sz_add hC, ?_⟩
  filter_upwards [h, g] with i hi gi x y
  simp only [Pi.add_apply, add_sub_add_comm]
  exact add_mem_add (hi x y) (gi x y)

theorem neg (h : Flat F) : Flat (-F) := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨_, hA.sz_image (fun _ a => -a), ?_⟩
  filter_upwards [h] with i hi x y
  simp only [Pi.neg_apply]
  exact mem_image.mpr ⟨_, hi x y, by abel⟩

theorem sub (h : Flat F) (g : Flat G) : Flat (F - G) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem linear (γ : ℕ → Tor) : Flat (fun i x => x • γ i) := by
  refine ⟨_, Mild.sz_singleton (fun _ => (0 : Tor)), .of_forall ?_⟩
  intro i x y
  simp only [add_zsmul, add_sub_cancel_left, sub_self, mem_singleton]

theorem zero : Flat 0 := by
  change Flat (fun _ _ => 0)
  simpa only [smul_zero] using linear (fun _ => 0)

/-- Multiplication of the input preserves the very same list of defects. -/
theorem comp (h : Flat F) (k : ℕ → ℤ) : Flat (fun i x => F i (k i * x)) := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, ?_⟩
  filter_upwards [h] with i hi x y
  rw [mul_add]
  exact hi _ _

/-- Multiplication of the output only acts on the centres, even for large multipliers. -/
theorem smul (h : Flat F) (k : ℕ → ℤ) : Flat (k • F) := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨_, hA.sz_image (fun i a => k i • a), ?_⟩
  filter_upwards [h] with i hi x y
  change k i • F i (x+y) - k i • F i x - k i • F i y ∈ _
  rw [← smul_sub, ← smul_sub]
  exact mem_image_of_mem _ (hi x y)

/-- The inputs need not themselves depend linearly on the argument. -/
theorem defect (h : Flat F) (x y : ℕ → ℤ → ℤ) :
    Listed 0 s (fun i t => F i (x i t + y i t) - F i (x i t) - F i (y i t)) := by
  obtain ⟨A, hA, h⟩ := h
  exact Listed.of_mem hA (h.mono fun i hi t _ => hi (x i t) (y i t))

theorem defect_sub (h : Flat F) (x y : ℕ → ℤ → ℤ) :
    Listed 0 s (fun i t => F i (x i t - y i t) - F i (x i t) + F i (y i t)) := by
  apply (h.defect (s := s) (fun i t => x i t - y i t) y).neg.congr
  filter_upwards with i t _
  simp only [Pi.neg_apply, sub_add_cancel]
  abel

end Flat

namespace Listed

/-- Move a change of variables from the function to its domain. -/
theorem image {x : ℕ → ℤ → ℤ} (h : Listed E s (fun i t => F i (x i t))) :
    Listed E (fun i => (s i).image (x i)) F := by
  obtain ⟨B, A, hB, hA, h⟩ := h
  refine ⟨B, A, hB, hA, ?_⟩
  filter_upwards [h] with i hi y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  exact hi a ha

/-- For flat functions, lists on two domains give a list on their sumset. -/
theorem add_set (h : Listed E s F) (g : Listed E t F) (hf : Flat F) :
    Listed E (fun i => s i + t i) F := by
  have hs : ∀ i z, z ∈ s i + t i → ∃ a ∈ s i, ∃ b ∈ t i, a + b = z :=
    fun _ _ hz => mem_add.mp hz
  choose! x hx y hy he using hs
  have h₁ := h.comp (t := fun i => s i + t i) x (.of_forall hx)
  have h₂ := g.comp (t := fun i => s i + t i) y (.of_forall hy)
  apply ((h₁.add h₂).add (hf.defect x y).of_zero).congr
  filter_upwards with i z hz
  simp only [Pi.add_apply, he i z hz]
  abel

theorem sub_set (h : Listed E s F) (g : Listed E t F) (hf : Flat F) :
    Listed E (fun i => s i - t i) F := by
  have hs : ∀ i z, z ∈ s i - t i → ∃ a ∈ s i, ∃ b ∈ t i, a - b = z :=
    fun _ _ hz => mem_sub.mp hz
  choose! x hx y hy he using hs
  have h₁ := h.comp (t := fun i => s i - t i) x (.of_forall hx)
  have h₂ := g.comp (t := fun i => s i - t i) y (.of_forall hy)
  apply ((h₁.sub h₂).add (hf.defect_sub x y).of_zero).congr
  filter_upwards with i z hz
  simp only [Pi.add_apply, Pi.sub_apply, he i z hz]
  abel

omit [Scale] in
/-- Cover an interval by `O(K)` translates of the difference set of a dense subset.
Ruzsa's covering lemma takes a maximal collection of disjoint translates. -/
theorem cover_bs {n : ℕ} {S : Finset ℤ} {K : ℝ} (hn : 0 < n) (hs : S ⊆ bs n)
    (hd : (n : ℝ) ≤ K * S.card) :
    ∃ T ⊆ bs n, (T.card : ℝ) ≤ 5*K ∧ bs n ⊆ T + (S - S) := by
  apply Finset.ruzsa_covering_add
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hd
    exact (Nat.cast_pos.mpr hn).not_ge hd
  have hsub : bs n + S ⊆ bs (2*n) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    have := mem_bs_bounds.mp (hs hz)
    rw [mem_bs_bounds] at hy ⊢
    omega
  have hc : (bs n + S).card ≤ 5*n := (card_le_card hsub).trans (by rw [card_bs]; omega)
  calc
    _ ≤ (5 : ℝ) * n := by exact_mod_cast hc
    _ ≤ 5*K*S.card := by rw [mul_assoc]; gcongr

omit [Scale] in
/-- Finite dense-to-all bound. For `x = t + (u-v)`, the list consists of `f t`,
a difference of centres and a difference of two defects. -/
theorem expand_finite {n : ℕ} {S : Finset ℤ} {K B : ℝ} {A C : Finset Tor} {f : ℤ → Tor}
    (h : ∀ x ∈ S, ∃ a ∈ A, ‖f x - a‖ ≤ B) (hf : ∀ x y, f (x+y) - f x - f y ∈ C)
    (hn : 0 < n) (hs : S ⊆ bs n) (hd : (n : ℝ) ≤ K * S.card) :
    ∃ L : Finset Tor, (L.card : ℝ) ≤ 5*K*A.card^2*C.card^2 ∧
      ∀ x ∈ bs n, ∃ a ∈ L, ‖f x - a‖ ≤ B+B := by
  obtain ⟨T, _, hT, hcover⟩ := cover_bs hn hs hd
  refine ⟨T.image f + (A - A) + (C - C), ?_, ?_⟩
  · have hc : (T.image f + (A - A) + (C - C)).card ≤
        T.card * (A.card * A.card) * (C.card * C.card) :=
      card_add_le.trans (Nat.mul_le_mul
        (card_add_le.trans (Nat.mul_le_mul card_image_le card_sub_le)) card_sub_le)
    calc
      _ ≤ (T.card : ℝ) * (A.card * A.card) * (C.card * C.card) := by exact_mod_cast hc
      _ ≤ _ := by rw [sq, sq]; gcongr
  intro x hx
  obtain ⟨t, ht, y, hy, rfl⟩ := mem_add.mp (hcover hx)
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hy
  obtain ⟨a, ha, ea⟩ := h u hu
  obtain ⟨b, hb, eb⟩ := h v hv
  have h₁ := hf t (u-v)
  have h₂ := hf (u-v) v
  rw [sub_add_cancel] at h₂
  refine ⟨_, add_mem_add (add_mem_add (mem_image_of_mem f ht) (sub_mem_sub ha hb))
    (sub_mem_sub h₁ h₂), ?_⟩
  rw [show f (t + (u-v)) - (f t + (a-b) +
      (f (t + (u-v)) - f t - f (u-v) - (f u - f (u-v) - f v))) =
      (f u - a) - (f v - b) by abel]
  exact (norm_sub_le _ _).trans (add_le_add ea eb)

/-- Extend from a set of inverse-moderate density to the entire interval. No
positivity hypothesis on the error scale or the radius is necessary. -/
theorem expand {b : ℕ → ℕ} (h : Listed E s F) (hf : Flat F)
    (hs : ∀ᶠ i in U, s i ⊆ bs (b i)) (hd : vn b ≪ₛ sz s) :
    Listed E (fun i => bs (b i)) F := by
  -- Density may be vacuous for the singleton interval at radius zero.
  rcases ev_cases (fun i => b i = 0) with h0 | h0
  · apply of_mild
    apply mild_one.mono (sz_nonneg _)
    to_ev
    filter_upwards [h0] with i hi
    simp [hi]
  obtain ⟨K, hK, hb⟩ := hd
  rw [abs_of_nonneg (vn_nonneg _), abs_of_nonneg (sz_nonneg _)] at hb
  obtain ⟨k, rfl⟩ : ∃ k, val k = K := Quot.exists_rep _
  obtain ⟨B, A, hB, hA, h⟩ := h
  obtain ⟨C, hC, hf⟩ := hf
  have hev : ∀ᶠ i in U, ∃ L : Finset Tor, (L.card : ℝ) ≤ 5*k i*(A i).card^2*(C i).card^2 ∧
      ∀ x ∈ bs (b i), ∃ a ∈ L, ‖F i x - a‖ ≤ B i + B i := by
    filter_upwards [h, hf, h0, hs, vle.mp hb] with i hi hfi h0i hsi hbi
    exact expand_finite hi hfi (Nat.pos_of_ne_zero h0i) hsi hbi
  obtain ⟨L, hL⟩ := ev_ex.mp hev
  refine ⟨fun i => B i + B i, L, hB.add hB, ?_, hL.mono fun _ hi => hi.2⟩
  apply ((((mild_const 5).mul hK).mul (hA.pow 2)).mul (hC.pow 2)).mono (sz_nonneg _)
  exact vle.mpr (hL.mono fun _ hi => hi.1)

end Listed

theorem Lin.expand {b : ℕ → ℕ} (h : Lin E s F) (hf : Flat F)
    (hs : ∀ᶠ i in U, s i ⊆ bs (b i)) (hd : vn b ≪ₛ sz s) :
    Lin E (fun i => bs (b i)) F := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ, hγ.expand (hf.sub (Flat.linear γ)) hs hd⟩

end E773
