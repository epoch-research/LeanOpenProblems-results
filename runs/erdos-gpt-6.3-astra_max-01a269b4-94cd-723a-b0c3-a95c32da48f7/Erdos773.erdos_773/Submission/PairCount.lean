import Submission.PairCountSoft

/-! # Multiplicity of any two slots of the cut form

First count the parameters with prescribed P1 and P2 via their sum and
difference. For any other pair, the Pythagorean identity gives a fixed
sum or difference of squares for the complementary pair. Each such
representation now fixes P1 and P2. -/
noncomputable section
open Filter Finset
namespace E773

def sites (r T : ℕ) : Finset (ZZ × ZZ) :=
  ((shell r) ×ˢ (box T)).filter fun z => Clean z.1 z.2

def fiberPair (F G : ZZ → ZZ → ℤ) (r T : ℕ) (x y : ℤ) :=
  (sites r T).filter fun z => F z.1 z.2 = x ∧ G z.1 z.2 = y

private def Valid (r T : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ n.natAbs ≤ 2 * (4*r*T)^2

private structure SiteArgs (r T : ℕ) (p a : ZZ) : Prop where
  plus : Valid r T (P1 p a + P2 p a)
  minus : Valid r T (P1 p a - P2 p a)
  d13 : Valid r T (pyV (P1 p a, P3 p a))
  s14 : Valid r T (pyU (P1 p a, P4 p a))
  s23 : Valid r T (pyU (P2 p a, P3 p a))
  d24 : Valid r T (pyV (P2 p a, P4 p a))
  d34 : Valid r T (pyV (P3 p a, P4 p a))

variable {r T : ℕ} {k : ℝ}

private theorem site_args {z : ZZ × ZZ} (hz : z ∈ sites r T) : SiteArgs r T z.1 z.2 := by
  rcases z with ⟨p,a⟩
  obtain ⟨h, hc⟩ := mem_filter.mp hz
  change Clean p a at hc
  obtain ⟨hp,ha⟩ := mem_product.mp h
  have hbox {b : ℕ} {q : ZZ} (hq : q ∈ box b) : q.1.natAbs ≤ b ∧ q.2.natAbs ≤ b := by
    simp only [box, mem_product, bs, mem_Icc] at hq
    omega
  obtain ⟨hc₁,hc₂⟩ := hbox (mem_filter.mp hp).1
  obtain ⟨ha₁,ha₂⟩ := hbox ha
  have prod {u v : ℤ} (hu : u.natAbs ≤ 2*r) (hv : v.natAbs ≤ T) :
      (u*v).natAbs ≤ 2*r*T := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hu hv
  have eq : 2*r*T + 2*r*T = 4*r*T := by ring
  have h1 : (P1 p a).natAbs ≤ 4*r*T := (Int.natAbs_add_le _ _).trans
    ((Nat.add_le_add (prod hc₁ ha₁) (prod hc₂ ha₂)).trans_eq eq)
  have h2 : (P2 p a).natAbs ≤ 4*r*T := (Int.natAbs_sub_le _ _).trans
    ((Nat.add_le_add (prod hc₁ ha₁) (prod hc₂ ha₂)).trans_eq eq)
  have h3 : (P3 p a).natAbs ≤ 4*r*T := (Int.natAbs_add_le _ _).trans
    ((Nat.add_le_add (prod hc₁ ha₂) (prod hc₂ ha₁)).trans_eq eq)
  have h4 : (P4 p a).natAbs ≤ 4*r*T := (Int.natAbs_sub_le _ _).trans
    ((Nat.add_le_add (prod hc₁ ha₂) (prod hc₂ ha₁)).trans_eq eq)
  have ht : (P1 p a).natAbs + (P2 p a).natAbs ≤ 2 * (4*r*T)^2 := by
    rw [two_mul]
    exact Nat.add_le_add (h1.trans (Nat.le_self_pow (by decide) _))
      (h2.trans (Nat.le_self_pow (by decide) _))
  have hs {x y : ℤ} (hx : x.natAbs ≤ 4*r*T) (hy : y.natAbs ≤ 4*r*T) :
      (x^2).natAbs + (y^2).natAbs ≤ 2 * (4*r*T)^2 := by
    rw [Int.natAbs_pow, Int.natAbs_pow, two_mul]; gcongr
  have hpm : (P1 p a + P2 p a) * (P1 p a - P2 p a) ≠ 0 := by
    rw [← sq_sub_sq]; exact sub_ne_zero.mpr hc.1
  have hn : P1 p a ^ 2 + P4 p a ^ 2 ≠ 0 := by
    intro he
    apply hc.1
    have := Pyth p a
    have e1 := sq_nonneg (P1 p a)
    have e2 := sq_nonneg (P2 p a)
    have e3 := sq_nonneg (P3 p a)
    have e4 := sq_nonneg (P4 p a)
    omega
  exact ⟨⟨left_ne_zero_of_mul hpm, (Int.natAbs_add_le _ _).trans ht⟩,
         ⟨right_ne_zero_of_mul hpm, (Int.natAbs_sub_le _ _).trans ht⟩,
         ⟨sub_ne_zero.mpr hc.2.1, (Int.natAbs_sub_le _ _).trans (hs h1 h3)⟩,
         ⟨hn, (Int.natAbs_add_le _ _).trans (hs h1 h4)⟩,
         ⟨(Pyth p a).symm.trans_ne hn, (Int.natAbs_add_le _ _).trans (hs h2 h3)⟩,
         ⟨sub_ne_zero.mpr hc.2.2.1.symm, (Int.natAbs_sub_le _ _).trans (hs h2 h4)⟩,
         ⟨sub_ne_zero.mpr hc.2.2.2.symm, (Int.natAbs_sub_le _ _).trans (hs h3 h4)⟩⟩

private def Budget (r T : ℕ) (k : ℝ) : Prop := ∀ n : ℤ, Valid r T n → ∀ S : Finset ZZ,
    ((∀ p ∈ S, p.1 * p.2 = n) ∨ (∀ p ∈ S, pyU p = n) ∨
      (∀ p ∈ S, pyV p = n)) → (S.card : ℝ) ≤ k

private def PairLe (r T : ℕ) (k : ℝ) (F G : ZZ → ZZ → ℤ) : Prop :=
  ∀ x y : ℤ, ((fiberPair F G r T x y).card : ℝ) ≤ k

private theorem pair12 (h : Budget r T k) : PairLe r T (k^2) P1 P2 := by
  intro x y
  let S := fiberPair P1 P2 r T x y
  change (S.card : ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · rw [he, card_empty, Nat.cast_zero]; exact sq_nonneg _
  obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
  have v := site_args hz
  subst x; subst y
  let f (z : ZZ × ZZ) : ZZ := (2*z.1.1, z.2.1)
  let g (z : ZZ × ZZ) : ZZ := (2*z.1.2, z.2.2)
  have hf : ((S.image f).card : ℝ) ≤ k := by
    apply h _ v.plus
    left
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hw
    rw [← h1, ← h2]; dsimp [f, P1, P2]; ring
  have hg : ((S.image g).card : ℝ) ≤ k := by
    apply h _ v.minus
    left
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hw
    rw [← h1, ← h2]; dsimp [g, P1, P2]; ring
  have inj : S.card ≤ (S.image f ×ˢ S.image g).card := by
    apply card_le_card_of_injOn (fun z => (f z, g z))
    · exact fun _ hw => mem_product.mpr ⟨mem_image_of_mem _ hw, mem_image_of_mem _ hw⟩
    · rintro ⟨⟨c,d⟩,⟨a,b⟩⟩ _ ⟨⟨c',d'⟩,⟨a',b'⟩⟩ _ he
      simp only [f,g,Prod.mk.injEq] at he ⊢
      omega
  rw [card_product] at inj
  refine (Nat.cast_le.mpr inj).trans ?_
  rw [Nat.cast_mul, sq]
  exact mul_le_mul hf hg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hf)

/-- The complementary pair is a representation of the same integer by `q`.
Within one of its fibers, `read12` recovers the pair counted above. -/
private theorem via_complement (hk : 1 ≤ k) (h : Budget r T k)
    (F G H I : ZZ → ZZ → ℤ) (q : ZZ → ℤ) (hq : q = pyU ∨ q = pyV)
    (he : ∀ p a, q (H p a, I p a) = q (F p a, G p a))
    (hv : ∀ p a, SiteArgs r T p a → Valid r T (q (F p a, G p a)))
    (read12 : ℤ → ℤ → ZZ → ZZ)
    (hd : ∀ p a, read12 (F p a) (G p a) (H p a, I p a) = (P1 p a, P2 p a)) :
    PairLe r T (k^3) F G := by
  intro x y
  let S := fiberPair F G r T x y
  let f (z : ZZ × ZZ) := (H z.1 z.2, I z.1 z.2)
  change (S.card : ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero]; exact pow_nonneg (zero_le_one.trans hk) _
  have v : Valid r T (q (x,y)) := by
    obtain ⟨z,hz⟩ := hne
    obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
    rw [← hx, ← hy]; exact hv _ _ (site_args hz)
  have him : ((S.image f).card : ℝ) ≤ k := by
    have hh : ∀ u ∈ S.image f, q u = q (x,y) := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      obtain ⟨_,hx,hy⟩ := mem_filter.mp hz
      rw [← hx, ← hy]; exact he _ _
    apply h _ v
    right
    rcases hq with rfl | rfl
    · exact .inl hh
    · exact .inr hh
  have hfib (u : ZZ) : ((S.filter fun z => f z = u).card : ℝ) ≤ k^2 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (pair12 h (read12 x y u).1 (read12 x y u).2)
    intro z hz
    obtain ⟨hz,hu⟩ := mem_filter.mp hz
    obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
    have eq : (P1 z.1 z.2, P2 z.1 z.2) = read12 x y u := by
      rw [← hx, ← hy, ← hu]; exact (hd _ _).symm
    exact mem_filter.mpr ⟨hz, congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  rw [card_eq_sum_card_image f S, Nat.cast_sum]
  refine (sum_le_sum fun u _ => hfib u).trans ?_
  rw [sum_const, nsmul_eq_mul, show k^3 = k*k^2 by ring]
  exact mul_le_mul_of_nonneg_right him (sq_nonneg _)

private theorem six_bounds (hk : 1 ≤ k) (h : Budget r T k) :
    PairLe r T (k^3) P1 P2 ∧ PairLe r T (k^3) P1 P3 ∧ PairLe r T (k^3) P1 P4 ∧
    PairLe r T (k^3) P2 P3 ∧ PairLe r T (k^3) P2 P4 ∧ PairLe r T (k^3) P3 P4 := by
  have d13 (p a : ZZ) : pyV (P2 p a, P4 p a) = pyV (P1 p a, P3 p a) := by
    have := Pyth p a; dsimp [pyV]; omega
  have d34 (p a : ZZ) : pyV (P1 p a, P2 p a) = pyV (P3 p a, P4 p a) := by
    have := Pyth p a; dsimp [pyV]; omega
  exact ⟨fun x y => (pair12 h x y).trans (pow_le_pow_right₀ hk (by decide)),
    via_complement hk h P1 P3 P2 P4 pyV (.inr rfl) d13 (fun _ _ v => v.d13)
      (fun x _ u => (x,u.1)) (fun _ _ => rfl),
    via_complement hk h P1 P4 P2 P3 pyU (.inl rfl) (fun p a => (Pyth p a).symm)
      (fun _ _ v => v.s14) (fun x _ u => (x,u.1)) (fun _ _ => rfl),
    via_complement hk h P2 P3 P1 P4 pyU (.inl rfl) Pyth (fun _ _ v => v.s23)
      (fun y _ u => (u.1,y)) (fun _ _ => rfl),
    via_complement hk h P2 P4 P1 P3 pyV (.inr rfl) (fun p a => (d13 p a).symm)
      (fun _ _ v => v.d24) (fun y _ u => (u.1,y)) (fun _ _ => rfl),
    via_complement hk h P3 P4 P1 P2 pyV (.inr rfl) d34 (fun _ _ v => v.d34)
      (fun _ _ u => u) (fun _ _ => rfl)⟩

private theorem reverse_pair {F G : ZZ → ZZ → ℤ} (h : PairLe r T k F G) :
    PairLe r T k G F := by
  intro x y
  have eq : fiberPair G F r T x y = fiberPair F G r T y x := by
    ext; simp [fiberPair, and_comm, and_assoc]
  rw [eq]; exact h y x

variable [Scale]

private theorem radius_le (i : ℕ) (hi : 80 ≤ R i) :
    2 * (4 * R i * extent i)^2 ≤ R i ^ ((2*D+1)*2+1) := by
  have eq : 4 * R i * extent i = 80 * N i := by
    rw [N_eq]; unfold extent spanR Q; ring
  have he : 80 * N i ≤ R i ^ (2*D+1) := by
    rw [pow_succ', pow_mul]; exact Nat.mul_le_mul_right _ hi
  rw [eq, pow_succ' _ ((2*D+1)*2), pow_mul _ (2*D+1) 2]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left he _)

/-- The six cut multiplicity bounds, without any function disequality obligations. -/
theorem pair_counts_six :
    ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, 1 ≤ k i ∧
      (∀ x y : ℤ, ((fiberPair P1 P2 (R i) (extent i) x y).card : ℝ) ≤ k i) ∧
      (∀ x y : ℤ, ((fiberPair P1 P3 (R i) (extent i) x y).card : ℝ) ≤ k i) ∧
      (∀ x y : ℤ, ((fiberPair P1 P4 (R i) (extent i) x y).card : ℝ) ≤ k i) ∧
      (∀ x y : ℤ, ((fiberPair P2 P3 (R i) (extent i) x y).card : ℝ) ≤ k i) ∧
      (∀ x y : ℤ, ((fiberPair P2 P4 (R i) (extent i) x y).card : ℝ) ≤ k i) ∧
      (∀ x y : ℤ, ((fiberPair P3 P4 (R i) (extent i) x y).card : ℝ) ≤ k i) := by
  obtain ⟨k,hk,h⟩ := reps_mild ((2*D+1)*2+1)
  refine ⟨fun i => k i ^ 3, hk.pow 3, ?_⟩
  filter_upwards [R_atTop 80,h] with i hi hrep
  refine ⟨one_le_pow₀ hrep.1, six_bounds hrep.1 ?_⟩
  exact fun n hn => hrep.2 n hn.1 (hn.2.trans (radius_le i hi))

open scoped Classical in
/-- Any two distinct slots of the cut form have uniformly mild joint multiplicity. -/
theorem pair_counts :
    ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, 1 ≤ k i ∧
      ∀ F G : ZZ → ZZ → ℤ, F ∈ ({P1,P2,P3,P4} : Finset _) →
        G ∈ ({P1,P2,P3,P4} : Finset _) → F ≠ G →
        ∀ x y : ℤ, ((fiberPair F G (R i) (extent i) x y).card : ℝ) ≤ k i := by
  obtain ⟨k,hk,h⟩ := pair_counts_six
  refine ⟨k,hk,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨h1,h12,h13,h14,h23,h24,h34⟩ := hi
  refine ⟨h1,?_⟩
  intro F G hF hG hne
  simp only [mem_insert, mem_singleton] at hF hG
  change PairLe (R i) (extent i) (k i) F G
  rcases hF with rfl|rfl|rfl|rfl <;> rcases hG with rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact h12
  · exact h13
  · exact h14
  · exact reverse_pair h12
  · exact (hne rfl).elim
  · exact h23
  · exact h24
  · exact reverse_pair h13
  · exact reverse_pair h23
  · exact (hne rfl).elim
  · exact h34
  · exact reverse_pair h14
  · exact reverse_pair h24
  · exact reverse_pair h34
  · exact (hne rfl).elim

end E773
