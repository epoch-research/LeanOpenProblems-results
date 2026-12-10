import Submission.P773GateData
import Submission.P773ChartCS

/-! # Elementary pruning of sorted positive native directions

The label is the pair `(m,n)` itself, not its hypotenuse. Distinct labels with the
same coefficient are counted, not identified. A short leg puts either `n` or
`m - n` in a narrow *positive* interval. Both chart tests and native directions
are unchanged when restricting to the resulting finset.
-/

namespace P773Angle
noncomputable section
open Finset P773Native
open scoped BigOperators ComplexConjugate

/-- This is definitionally the `P773Gate.mnDir` used by the signed records module. -/
def dir (p : ℕ × ℕ) : Dirs := ⟨p.1^2 + p.2^2, p.1^2 - p.2^2, 2*p.1*p.2⟩

variable {E : Finset (ℕ × ℕ)} {P N K L : ℕ}

/-- In a difference-leg fiber, `m+n` divides the fixed value and determines `m-n`. -/
theorem u_fiber_le_divisors (hs : ∀ p ∈ E, p.2 < p.1) (j : ℕ) :
    (E.filter (fun p => (dir p).u = j)).card ≤ j.divisors.card := by
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
  · intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    change p.1^2 - p.2^2 = j at he
    rw [Nat.pow_two_sub_pow_two] at he
    rw [← he]
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right ..,
      (Nat.mul_pos (by have := hs p h; omega) (Nat.sub_pos_of_lt (hs p h))).ne'⟩
  · intro p hp r hr hpr
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hr,hf⟩ := mem_filter.mp hr
    have h₁ := hs p hp; have h₂ := hs r hr
    change p.1 + p.2 = r.1 + r.2 at hpr
    have hprod := he.trans hf.symm
    change p.1^2 - p.2^2 = r.1^2 - r.2^2 at hprod
    rw [Nat.pow_two_sub_pow_two, Nat.pow_two_sub_pow_two, hpr] at hprod
    have hd := mul_left_cancel₀ (by omega : r.1 + r.2 ≠ 0) hprod
    exact Prod.ext (by omega) (by omega)

/-- In a product-leg fiber `m` is a positive divisor and determines `2*n`. -/
theorem v_fiber_le_divisors (hs : ∀ p ∈ E, 0 < p.2 ∧ p.2 < p.1) (j : ℕ) :
    (E.filter (fun p => (dir p).v = j)).card ≤ j.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    obtain ⟨hn,hm⟩ := hs p h
    have hpos := hn.trans hm
    rw [← he]; change p.1 ∈ (2*p.1*p.2).divisors
    exact Nat.mem_divisors.mpr ⟨⟨2*p.2, by ring⟩, by positivity⟩
  · intro p hp r hr hpr
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨_,hf⟩ := mem_filter.mp hr
    obtain ⟨hn,hm⟩ := hs p hp
    have hpos := hn.trans hm
    change p.1 = r.1 at hpr
    have hprod := he.trans hf.symm
    change 2*p.1*p.2 = 2*r.1*r.2 at hprod
    rw [← hpr] at hprod
    exact Prod.ext hpr (mul_left_cancel₀ (by positivity : 2*p.1 ≠ 0) hprod)

/-- All three marginal bounds, with only a hypotenuse cap and the divisor budget
through the largest hypotenuse. No primitivity or angle hypothesis enters. -/
theorem coefficient_fiber {B : ℕ} (hs : ∀ p ∈ E, 0 < p.2 ∧ p.2 < p.1)
    (hB : ∀ p ∈ E, (dir p).q ≤ B)
    (hq : ∀ j : ℕ, (E.filter (fun p => (dir p).q = j)).card ≤ K)
    (hτ : ∀ j : ℕ, 0 < j → j ≤ B → j.divisors.card ≤ K)
    (r : Dirs → ℕ) (hr : r ∈ ({Dirs.q, Dirs.u, Dirs.v} : Set _)) (j : ℕ) :
    (E.filter (fun p => r (dir p) = j)).card ≤ K := by
  by_cases hn : (E.filter (fun p => r (dir p) = j)).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := hs p hp
    have hpos := h₁.trans h₂
    have htop := hB p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact hq j
    · apply (u_fiber_le_divisors (fun x hx => (hs x hx).2) j).trans
      apply hτ <;> rw [← he]
      · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h₂ two_ne_zero)
      · exact (Nat.sub_le ..).trans ((Nat.le_add_right ..).trans htop)
    · apply (v_fiber_le_divisors hs j).trans
      apply hτ <;> rw [← he]
      · change 0 < 2*p.1*p.2; positivity
      · exact (two_mul_le_add_sq p.1 p.2).trans htop
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- The surviving labels, in the original order of the two coordinates. -/
def prune (E : Finset (ℕ × ℕ)) (L : ℕ) : Finset (ℕ × ℕ) :=
  E.filter fun p => (dir p).q ≤ L*(dir p).u ∧ (dir p).q ≤ L*(dir p).v

theorem prune_subset (E : Finset (ℕ × ℕ)) (L : ℕ) : prune E L ⊆ E := filter_subset ..

@[simp] theorem mem_prune {p : ℕ × ℕ} : p ∈ prune E L ↔
    p ∈ E ∧ (dir p).q ≤ L*(dir p).u ∧ (dir p).q ≤ L*(dir p).v := mem_filter

/-- A small difference leg forces the *positive gap* `m-n` to be small. -/
theorem gap_mul_lt_fst {p : ℕ × ℕ} (hs : p.2 ≤ p.1) (h : L*(dir p).u < (dir p).q) :
    (p.1-p.2)*L < p.1 := by
  change L*(p.1^2-p.2^2) < p.1^2+p.2^2 at h
  rw [Nat.pow_two_sub_pow_two] at h
  apply Nat.lt_of_mul_lt_mul_right (a := p.1+p.2)
  calc
    _ = L*((p.1+p.2)*(p.1-p.2)) := by ring
    _ < _ := h
    _ ≤ p.1*(p.1+p.2) := by nlinarith only [Nat.mul_le_mul_right p.2 hs]

/-- A small product leg forces the *positive coordinate* `n` to be small. -/
theorem snd_mul_lt_fst {p : ℕ × ℕ} (hs : p.2 ≤ p.1) (h : L*(dir p).v < (dir p).q) :
    p.2*L < p.1 := by
  change L*(2*p.1*p.2) < p.1^2+p.2^2 at h
  apply Nat.lt_of_mul_lt_mul_right (a := 2*p.1)
  calc
    _ = L*(2*p.1*p.2) := by ring
    _ < _ := h
    _ ≤ p.1*(2*p.1) := by nlinarith only [Nat.pow_le_pow_left hs 2]

private theorem strip_card {S : Finset (ℕ × ℕ)} {M : ℕ} (hL : 0 < L) (w : ℕ × ℕ → ℕ)
    (hb : ∀ p ∈ S, (0 < p.1 ∧ p.1 ≤ M) ∧ (0 < w p ∧ w p*L ≤ M))
    (hi : Set.InjOn (fun p => (p.1,w p)) (S : Set (ℕ × ℕ))) : S.card*L ≤ M^2 := by
  have hc : S.card ≤ ((Icc 1 M) ×ˢ Icc 1 (M/L)).card := by
    apply card_le_card_of_injOn (fun p => (p.1,w p)) _ hi
    intro p hp
    obtain ⟨hm, hw, ht⟩ := hb p hp
    exact mem_product.mpr ⟨mem_Icc.mpr hm,mem_Icc.mpr ⟨hw,(Nat.le_div_iff_mul_le hL).2 ht⟩⟩
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
  calc
    _ ≤ (M*(M/L))*L := Nat.mul_le_mul_right _ hc
    _ = M*((M/L)*L) := Nat.mul_assoc ..
    _ ≤ M^2 := by simpa only [sq] using Nat.mul_le_mul_left M (Nat.div_mul_le_self M L)

/-- Size of the removed set, with no additive boundary error. For `M=4*P` the
right hand side is `32*P^2`, and this holds before any arithmetic thinning. -/
theorem bad_card_mul_le {M : ℕ} (hpairs : ∀ p ∈ E, 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ M)
    (hL : 0 < L) : (E \ prune E L).card * L ≤ 2*M^2 := by
  let U := E.filter fun p => L*(dir p).u < (dir p).q
  let V := E.filter fun p => L*(dir p).v < (dir p).q
  have hu : U.card*L ≤ M^2 := by
    apply strip_card hL (fun p => p.1-p.2)
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hn,hm,hM⟩ := hpairs p hp
      exact ⟨⟨hn.trans hm,hM⟩, Nat.sub_pos_of_lt hm, (gap_mul_lt_fst hm.le he).le.trans hM⟩
    · intro p hp r hr hpr
      have hm := (hpairs p (mem_filter.mp hp).1).2.1
      have hm' := (hpairs r (mem_filter.mp hr).1).2.1
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hpr
      exact Prod.ext h₁ (by omega)
  have hv : V.card*L ≤ M^2 := by
    apply strip_card hL Prod.snd
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hn,hm,hM⟩ := hpairs p hp
      exact ⟨⟨hn.trans hm,hM⟩, hn, (snd_mul_lt_fst hm.le he).le.trans hM⟩
    · intro p _ r _ h; exact h
  have hs : E \ prune E L ⊆ U ∪ V := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    by_cases hu : (dir p).q ≤ L*(dir p).u
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,lt_of_not_ge (fun h => hn (mem_prune.mpr ⟨hp,hu,h⟩))⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,lt_of_not_ge hu⟩)
  have hc := Nat.mul_le_mul_right L ((card_le_card hs).trans (card_union_le U V))
  rw [Nat.add_mul] at hc
  omega

/- Removing multiplicity when passing from source tags to sorted pairs -/

/-- On ordered pairs of representatives of *distinctly labelled prime norms*,
a product has at most two factorizations (a pair and its swap). Valid on any
subset, in particular a D4 branch of `S.offDiag`. Equal primes cause no issue. -/
theorem prime_product_fiber_le_two {α : Type*} {S : Finset α} {T : Finset (α × α)}
    (ν : α → ℕ) (hT : ∀ x ∈ T, x.1 ∈ S ∧ x.2 ∈ S)
    (hprime : ∀ a ∈ S, (ν a).Prime) (hinj : Set.InjOn ν (S : Set α)) (j : ℕ) :
    (T.filter (fun x => ν x.1 * ν x.2 = j)).card ≤ 2 := by
  classical
  let F := T.filter fun x => ν x.1 * ν x.2 = j
  change F.card ≤ 2
  by_cases hn : F.Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := hT p hp
    have hsub : F ⊆ {p, p.swap} := by
      intro x hx
      obtain ⟨hx,he'⟩ := mem_filter.mp hx
      obtain ⟨hx₁,hx₂⟩ := hT x hx
      have h := he'.trans he.symm
      have hd : ν x.1 ∣ ν p.1 * ν p.2 := h ▸ Nat.dvd_mul_right _ _
      have hxp := hprime _ hx₁
      rcases hxp.dvd_mul.mp hd with h₁ | h₂
      · have hfst := (Nat.prime_dvd_prime_iff_eq hxp (hprime _ hp₁)).mp h₁
        have hsnd : ν x.2 = ν p.2 := mul_left_cancel₀ hxp.ne_zero (by rwa [← hfst] at h)
        exact mem_insert.mpr (Or.inl (Prod.ext (hinj hx₁ hp₁ hfst) (hinj hx₂ hp₂ hsnd)))
      · have hfst := (Nat.prime_dvd_prime_iff_eq hxp (hprime _ hp₂)).mp h₂
        have hsnd : ν x.2 = ν p.1 := mul_left_cancel₀ hxp.ne_zero
          (by rwa [mul_comm (ν p.1), ← hfst] at h)
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr
          (Prod.ext (hinj hx₁ hp₂ hfst) (hinj hx₂ hp₁ hsnd))))
    exact (card_le_card hsub).trans (by simpa using card_insert_le p {p.swap})
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Quantitative transfer to the finset image: the source cap on `q` bounds
the actual *label* fibers of `z`. This deals with any repeated sorted pairs;
no inverse to the sorting operation is used. -/
theorem image_thinning {α : Type*} (T : Finset α) (z : α → ℕ × ℕ) (C : ℕ)
    (hcap : ∀ j : ℕ, (T.filter (fun x => (dir (z x)).q = j)).card ≤ C)
    (W : ℕ × ℕ → ℝ) (hW : ∀ p ∈ T.image z, 0 ≤ W p) :
    (∀ j : ℕ, ((T.image z).filter (fun p => (dir p).q = j)).card ≤ C) ∧
    T.card ≤ C*(T.image z).card ∧
    (∑ x ∈ T, W (z x)) ≤ (C:ℝ)*∑ p ∈ T.image z, W p := by
  classical
  have maps : ∀ x ∈ T, z x ∈ T.image z := fun _ => mem_image_of_mem z
  have hf (p : ℕ × ℕ) : (T.filter (fun x => z x = p)).card ≤ C := by
    apply (card_le_card (t := T.filter (fun x => (dir (z x)).q = (dir p).q)) ?_).trans (hcap _)
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,congrArg (fun a => (dir a).q) he⟩
  refine ⟨fun j => ?_, card_le_mul_card_image_of_maps_to maps C (fun p _ => hf p), ?_⟩
  · rw [filter_image]
    exact card_image_le.trans (hcap j)
  · rw [← sum_fiberwise_of_maps_to' maps W, mul_sum]
    exact sum_le_sum (fun p hp => by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf p) (hW p hp))

/-- Prime labels instantiate `image_thinning` at `C=2` knowing only the identity
for `q` on this source set. No sign convention or raw-kernel assumption is hidden. -/
theorem prime_image_thinning {α : Type*} {S : Finset α} (T : Finset (α × α))
    (ν : α → ℕ) (hT : ∀ x ∈ T, x.1 ∈ S ∧ x.2 ∈ S)
    (hprime : ∀ a ∈ S, (ν a).Prime) (hinj : Set.InjOn ν (S : Set α))
    (z : α × α → ℕ × ℕ) (hz : ∀ x ∈ T, (dir (z x)).q = ν x.1 * ν x.2)
    (W : ℕ × ℕ → ℝ) (hW : ∀ p ∈ T.image z, 0 ≤ W p) :
    (∀ j : ℕ, ((T.image z).filter (fun p => (dir p).q = j)).card ≤ 2) ∧
    T.card ≤ 2*(T.image z).card ∧
    (∑ x ∈ T, W (z x)) ≤ 2*∑ p ∈ T.image z, W p := by
  have hcap (j : ℕ) : (T.filter (fun x => (dir (z x)).q = j)).card ≤ 2 := by
    apply (card_le_card (t := T.filter (fun x => ν x.1 * ν x.2 = j)) ?_).trans
      (prime_product_fiber_le_two ν hT hprime hinj j)
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, (hz x hx).symm.trans he⟩
  exact_mod_cast image_thinning T z 2 hcap W hW

/- Uniform size of charts, including all endpoint crops. -/

/-- Every solution `((x,y),(z,s))` maps injectively to the already counted
plane point `(s,y,x)`. Indeed `q*s = u*y-v*x`, and `q*z = u*x+v*y` determines
`z`. We do not change the kernel, complete a Fourier sum, or divide by a leg. -/
theorem solutions_card_mul {c : Dirs} (hc : c.Proper) (hN : c.q ≤ N) :
    (solutions N c).card*c.q ≤ 9*N^2 := by
  let F (p : (ℤ × ℤ) × (ℤ × ℤ)) : P773ChartCS.Point := (p.2.2,p.1.2,p.1.1)
  have hcard : (solutions N c).card ≤ (P773ChartCS.plane N c).card := by
    apply card_le_card_of_injOn F
    · intro p hp
      change p ∈ solutions N c at hp
      simp only [solutions,mem_filter,mem_product] at hp
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨hp.1.2.2,mem_product.mpr ⟨hp.1.1.2,hp.1.1.1⟩⟩,?_⟩
      change (c.q:ℤ)*p.2.2 = c.u*p.1.2 - c.v*p.1.1
      rw [hp.2.2]; ring
    · intro p hp r hr he
      obtain ⟨hs,hxy⟩ := Prod.mk.inj he
      obtain ⟨hy,hx⟩ := Prod.mk.inj hxy
      refine Prod.ext (Prod.ext hx hy) (Prod.ext ?_ hs)
      apply mul_left_cancel₀ (by exact_mod_cast hc.1.ne' : (c.q:ℤ) ≠ 0)
      rw [(mem_filter.mp hp).2.1,(mem_filter.mp hr).2.1,hx,hy]
  exact (Nat.mul_le_mul_right _ hcard).trans (P773ChartCS.plane_card hc hN)

/-- Aspect-independent chart bound. Unit bounds are needed only on the box;
values of the four functions outside the crop can be arbitrary. -/
theorem chart_norm_le_nine_on {c : Dirs} (hc : c.Proper) (hN : c.q ≤ N)
    (f a g w : ℤ → ℂ)
    (hf : ∀ x ∈ MidpointCombGram773.box N, ‖f x‖ ≤ 1)
    (ha : ∀ x ∈ MidpointCombGram773.box N, ‖a x‖ ≤ 1)
    (hg : ∀ x ∈ MidpointCombGram773.box N, ‖g x‖ ≤ 1)
    (hw : ∀ x ∈ MidpointCombGram773.box N, ‖w x‖ ≤ 1) : ‖chart N c f a g w‖ ≤ 9 := by
  let A (p : (ℤ × ℤ) × (ℤ × ℤ)) := f p.1.1 * a p.1.2 * conj (g p.2.1 * w p.2.2)
  have hA : ‖∑ p ∈ solutions N c, A p‖ ≤ ((solutions N c).card:ℝ) := calc
    _ ≤ _ := norm_sum_le ..
    _ ≤ ∑ _ ∈ solutions N c, (1:ℝ) := by
      apply sum_le_sum; intro p hp
      simp only [solutions,mem_filter,mem_product] at hp
      simp only [A,norm_mul,Complex.norm_conj]
      calc
        _ ≤ ((1:ℝ)*1)*(1*1) := by
          gcongr <;> first | exact hf _ hp.1.1.1 | exact ha _ hp.1.1.2 | exact hg _ hp.1.2.1 | exact hw _ hp.1.2.2
        _ = _ := by norm_num
    _ = _ := by simp
  have hNr : (0:ℝ) < N := by exact_mod_cast hc.1.trans_le hN
  rw [chart,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hA (by positivity : (0:ℝ) ≤ c.q/N^2)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (c.q:ℝ)]
  exact_mod_cast solutions_card_mul hc hN

/-- Native-slot specialization. -/
theorem chart_norm_le_nine {c : Dirs} (hc : c.Proper) (hN : c.q ≤ N)
    (f a g w : ℤ → ℂ) (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w) :
    ‖chart N c f a g w‖ ≤ 9 :=
  chart_norm_le_nine_on hc hN f a g w (fun x _ => hf.1 x) (fun x _ => ha.1 x)
    (fun x _ => hg.1 x) (fun x _ => hw.1 x)

/- Retention of mass and coefficient bounds. -/

/-- The discarded budget at cutoff `K^10`. It suffices to pay twice the cost of
every omitted label even at weight 100, measured against `E.card / K`. -/
theorem discarded_budget (hK : 4 ≤ K)
    (hpairs : ∀ p ∈ E, 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4*P) (hdens : P^2 ≤ E.card*K) :
    200*K*(E \ prune E (K^10)).card ≤ E.card := by
  let B := E \ prune E (K^10)
  have hk : 0 < K := by omega
  have hB : B.card*K^10 ≤ 32*P^2 := calc
    _ ≤ 2*(4*P)^2 := bad_card_mul_le hpairs (pow_pos hk 10)
    _ = _ := by ring
  have hc : 6400 ≤ K^8 := (by decide : 6400 ≤ 4^8).trans (Nat.pow_le_pow_left hK 8)
  change 200*K*B.card ≤ E.card
  apply Nat.le_of_mul_le_mul_right (c := K^8*K) _ (Nat.mul_pos (pow_pos hk 8) hk)
  calc
    _ = 200*(B.card*K^10) := by ring
    _ ≤ 200*(32*P^2) := Nat.mul_le_mul_left _ hB
    _ ≤ 200*(32*(E.card*K)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdens)
    _ = E.card*(6400*K) := by ring
    _ ≤ E.card*(K^8*K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)

/-- Both label density and the actual large sum survive. This purely elementary
step can also be used with weights other than chart norms. -/
theorem prune_half (hK : 4 ≤ K)
    (hpairs : ∀ p ∈ E, 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4*P) (hdens : P^2 ≤ E.card*K)
    (W : ℕ × ℕ → ℝ) (hW : ∀ p ∈ E, W p ≤ 100)
    (sig : (E.card:ℝ) ≤ (K:ℝ)*∑ p ∈ E, W p) :
    E.card ≤ 2*(prune E (K^10)).card ∧
    (∑ p ∈ E, W p) ≤ 2*∑ p ∈ prune E (K^10), W p := by
  let F := prune E (K^10)
  let B := E \ F
  have hFE : F ⊆ E := prune_subset ..
  have hb : 200*K*B.card ≤ E.card := discarded_budget hK hpairs hdens
  constructor
  · have hc : B.card + F.card = E.card := card_sdiff_add_card_eq_card hFE
    have hb' : 2*B.card ≤ E.card := (Nat.mul_le_mul_right B.card (by omega : 2 ≤ 200*K)).trans hb
    change E.card ≤ 2*F.card; omega
  · have hw : (∑ p ∈ B, W p) ≤ (B.card:ℝ)*100 := by
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul B W 100 (fun p hp => hW p (mem_sdiff.mp hp).1)
    have hKr : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hsmall : 2*(∑ p ∈ B, W p) ≤ ∑ p ∈ E, W p := by
      apply (mul_le_mul_iff_left₀ hKr).mp
      calc
        _ ≤ (2*((B.card:ℝ)*100))*K := by gcongr
        _ = 200*(K:ℝ)*B.card := by ring
        _ ≤ E.card := by exact_mod_cast hb
        _ ≤ _ := by simpa [mul_comm (K:ℝ)] using sig
    have hadd : (∑ p ∈ B, W p) + ∑ p ∈ F, W p = ∑ p ∈ E, W p := sum_sdiff hFE
    change (∑ p ∈ E, W p) ≤ 2*∑ p ∈ F, W p
    linarith only [hsmall,hadd]

/-- Upper height implies the ordinary coordinate bound; no Gaussian-coordinate
formula is needed once the sorted pair and height are known. -/
theorem fst_le_of_height {p : ℕ × ℕ} (h : (dir p).q ≤ 16*P^2) : p.1 ≤ 4*P := by
  apply (Nat.pow_le_pow_iff_left two_ne_zero).mp
  calc
    p.1^2 ≤ (dir p).q := Nat.le_add_right ..
    _ ≤ 16*P^2 := h
    _ = (4*P)^2 := by ring

/-- On the gate scale all primes' chart heights are at most the crop size. -/
theorem q_le_scale {q : ℕ} (hP : 2 ≤ P) (hN : N = P^32) (h : q ≤ 16*P^2) : q ≤ N := by
  have h16 : 16 ≤ P^4 := (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_left hP 4)
  calc
    _ ≤ 16*P^2 := h
    _ ≤ P^4*P^2 := Nat.mul_le_mul_right _ h16
    _ = P^6 := by ring
    _ ≤ P^32 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = N := hN.symm

/-- The exact data used by both native-gate constructors, at the enlarged loss.
The pruned label set does not depend on the slots. The horizon `2*N` on `.divCap`
is for signed horizontal records and is *not* deduced from the family budget. -/
structure Pruned (E : Finset (ℕ × ℕ)) (P N K : ℕ) (W : ℕ × ℕ → ℝ) : Prop where
  family : P773Gate.Family (prune E (K^10)) dir P N (K^16)
  pairs : ∀ p ∈ prune E (K^10), 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4*P
  halfCard : E.card ≤ 2*(prune E (K^10)).card
  halfSignal : (∑ p ∈ E, W p) ≤ 2*∑ p ∈ prune E (K^10), W p
  signal : ((prune E (K^10)).card : ℝ) ≤ ((K^16:ℕ):ℝ)*∑ p ∈ prune E (K^10), W p
  divCap : ∀ j : ℕ, 0 < j → j ≤ 2*N → j.divisors.card ≤ K^16

/-- Build the gate family and retain its signal from any nonnegative weights
bounded by 100 on the original set. -/
theorem prune_family_of_weight (hscale : N = P^32) (hK : 4 ≤ K) (hshort : (K^16)^4 ≤ P)
    (hdens : P^2 ≤ E.card*K)
    (hpairs : ∀ p ∈ E, 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4*P)
    (hproper : ∀ p ∈ E, (dir p).Proper)
    (heights : ∀ p ∈ E, P^2 ≤ (dir p).q ∧ (dir p).q ≤ 16*P^2)
    (hq : ∀ j : ℕ, (E.filter (fun p => (dir p).q = j)).card ≤ K)
    (hτ : ∀ j : ℕ, 0 < j → j ≤ max (4096*P^6) (2*N) → j.divisors.card ≤ K)
    (W : ℕ × ℕ → ℝ) (hW : ∀ p ∈ E, 0 ≤ W p ∧ W p ≤ 100)
    (sig : (E.card:ℝ) ≤ (K:ℝ)*∑ p ∈ E, W p) : Pruned E P N K W := by
  let F := prune E (K^10)
  have hFE : F ⊆ E := prune_subset ..
  have hk : 0 < K := by omega
  have hP : 0 < P := (pow_pos (pow_pos hk 16) 4).trans_le hshort
  have hKK : K ≤ K^16 := Nat.le_self_pow (by decide) _
  have h2K : 2*K ≤ K^16 := calc
    _ ≤ K*K := Nat.mul_le_mul_right _ (by omega)
    _ = K^2 := by ring
    _ ≤ K^16 := Nat.pow_le_pow_right hk (by decide)
  have hsub : K^10 ≤ K^16 := Nat.pow_le_pow_right hk (by decide)
  have hheight : 16*P^2 ≤ max (4096*P^6) (2*N) :=
    (Nat.mul_le_mul (by decide : 16 ≤ 4096) (Nat.pow_le_pow_right hP (by decide : 2 ≤ 6))).trans (le_max_left ..)
  have hcap := coefficient_fiber (fun p hp => ⟨(hpairs p hp).1,(hpairs p hp).2.1⟩)
    (fun p hp => (heights p hp).2) hq (fun j hj hb => hτ j hj (hb.trans hheight))
  obtain ⟨hcard,hhalf⟩ := prune_half hK hpairs hdens W (fun p hp => (hW p hp).2) sig
  refine ⟨⟨hscale, (by decide : 65536 ≤ 4^16).trans (Nat.pow_le_pow_left hK 16), hshort,
    ?_, fun p hp => hproper p (hFE hp), fun p hp => heights p (hFE hp), ?_, ?_,
    fun j hj hb => (hτ j hj (hb.trans (le_max_left ..))).trans hKK⟩,
    fun p hp => hpairs p (hFE hp),hcard,hhalf,?_,
    fun j hj hb => (hτ j hj (hb.trans (le_max_right ..))).trans hKK⟩
  · calc
      _ ≤ E.card*K := hdens
      _ ≤ (2*F.card)*K := Nat.mul_le_mul_right _ hcard
      _ = F.card*(2*K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2K
  · intro p hp
    have ha := (mem_prune.mp hp).2
    exact ⟨ha.1.trans (Nat.mul_le_mul_right _ hsub),ha.2.trans (Nat.mul_le_mul_right _ hsub)⟩
  · intro r hr j
    exact (card_le_card (filter_subset_filter _ hFE)).trans ((hcap r hr j).trans hKK)
  · have hn : 0 ≤ ∑ p ∈ F, W p := sum_nonneg (fun p hp => (hW p (hFE hp)).1)
    calc
      (F.card:ℝ) ≤ E.card := by exact_mod_cast card_le_card hFE
      _ ≤ (K:ℝ)*∑ p ∈ E, W p := sig
      _ ≤ (K:ℝ)*(2*∑ p ∈ F, W p) := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg K)
      _ = ((2*K:ℕ):ℝ)*(∑ p ∈ F, W p) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h2K) hn

/-- **Sorted native charts to the pruned gate family.** The individual `≤ 9`
chart bound follows from the primitive chart geometry and the crop, not from
the desired angular restriction. In particular the weight estimate is valid
on *all* discarded labels. -/
theorem prune_family (hscale : N = P^32) (hK : 4 ≤ K) (hshort : (K^16)^4 ≤ P)
    (hdens : P^2 ≤ E.card*K)
    (hpairs : ∀ p ∈ E, 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4*P)
    (hproper : ∀ p ∈ E, (dir p).Proper)
    (heights : ∀ p ∈ E, P^2 ≤ (dir p).q ∧ (dir p).q ≤ 16*P^2)
    (hq : ∀ j : ℕ, (E.filter (fun p => (dir p).q = j)).card ≤ K)
    (hτ : ∀ j : ℕ, 0 < j → j ≤ max (4096*P^6) (2*N) → j.divisors.card ≤ K)
    (f a g w : ℤ → ℂ) (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w)
    (sig : (E.card:ℝ) ≤ (K:ℝ)*∑ p ∈ E, ‖chart N (dir p) f a g w‖) :
    Pruned E P N K (fun p => ‖chart N (dir p) f a g w‖) := by
  have hP : 2 ≤ P := calc
    2 ≤ K := by omega
    _ ≤ K^16 := Nat.le_self_pow (by decide) _
    _ ≤ (K^16)^4 := Nat.le_self_pow (by decide) _
    _ ≤ P := hshort
  apply prune_family_of_weight hscale hK hshort hdens hpairs hproper heights hq hτ _ _ sig
  intro p hp
  exact ⟨norm_nonneg _, (chart_norm_le_nine (hproper p hp) (q_le_scale hP hscale (heights p hp).2)
    f a g w hf ha hg hw).trans (by norm_num)⟩

/-- Already `τ(6)=4`: on a positive scale the divisor budget supplies the small
numerical lower bound on the original `K` required by the discard estimate. -/
theorem four_le_of_budget (hP : 0 < P)
    (hτ : ∀ j : ℕ, 0 < j → j ≤ max (4096*P^6) (2*N) → j.divisors.card ≤ K) : 4 ≤ K := by
  have hp6 := pow_pos hP 6
  exact (by decide : 4 ≤ (6:ℕ).divisors.card).trans (hτ 6 (by decide)
    ((by omega : 6 ≤ 4096*P^6).trans (le_max_left ..)))

/-- Input adapter for a prime chart extraction. Its original loss `k` need not
bound `τ`; one may take `K` to be the max of that loss and a divisor budget.
The branch and all four functions are left fixed. -/
theorem prune_prime_family {k : ℕ} (hP : 0 < P) (hscale : N = P^32) (hshort : K^64 ≤ P)
    (hk : k ≤ K) (hdens : P^2 ≤ E.card*k)
    (hpairs : ∀ p ∈ E, 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4*P)
    (hproper : ∀ p ∈ E, (dir p).Proper)
    (heights : ∀ p ∈ E, P^2 ≤ (dir p).q ∧ (dir p).q ≤ 16*P^2)
    (hq : ∀ j : ℕ, (E.filter (fun p => (dir p).q = j)).card ≤ 2)
    (hτ : ∀ j : ℕ, 0 < j → j ≤ max (4096*P^6) (2*N) → j.divisors.card ≤ K)
    (f a g w : ℤ → ℂ) (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w)
    (sig : (E.card:ℝ) ≤ (k:ℝ)*∑ p ∈ E, ‖chart N (dir p) f a g w‖) :
    Pruned E P N K (fun p => ‖chart N (dir p) f a g w‖) := by
  have hK := four_le_of_budget hP hτ
  apply prune_family hscale hK (by simpa only [← pow_mul] using hshort)
    (hdens.trans (Nat.mul_le_mul_left _ hk)) hpairs hproper heights (fun j => (hq j).trans (by omega))
    hτ f a g w hf ha hg hw
  exact sig.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sum_nonneg fun _ _ => norm_nonneg _))

/-- Version with the original divided signal and an existential subset. Here the
coordinate ceiling and the small lower bound on `K` are both consequences. -/
theorem exists_pruned_family (hP : 0 < P) (hscale : N = P^32) (hshort : K^64 ≤ P)
    (hdens : P^2 ≤ K*E.card) (hs : ∀ p ∈ E, 0 < p.2 ∧ p.2 < p.1)
    (hproper : ∀ p ∈ E, (dir p).Proper)
    (heights : ∀ p ∈ E, P^2 ≤ (dir p).q ∧ (dir p).q ≤ 16*P^2)
    (hq : ∀ j : ℕ, (E.filter (fun p => (dir p).q = j)).card ≤ K)
    (hτ : ∀ j : ℕ, 0 < j → j ≤ max (4096*P^6) (2*N) → j.divisors.card ≤ K)
    (f a g w : ℤ → ℂ) (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w)
    (sig : (E.card:ℝ)/K ≤ ∑ p ∈ E, ‖chart N (dir p) f a g w‖) :
    ∃ E' ⊆ E, P773Gate.Family E' dir P N (K^16) ∧
      (E'.card:ℝ) ≤ ((K^16:ℕ):ℝ)*∑ p ∈ E', ‖chart N (dir p) f a g w‖ ∧
      E.card ≤ 2*E'.card ∧
      (∑ p ∈ E, ‖chart N (dir p) f a g w‖) ≤ 2*∑ p ∈ E', ‖chart N (dir p) f a g w‖ := by
  have hK := four_le_of_budget hP hτ
  have hKr : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have D := prune_family hscale hK (by simpa only [← pow_mul] using hshort)
    (by simpa only [Nat.mul_comm K] using hdens) (fun p hp => ⟨(hs p hp).1,(hs p hp).2,
      fst_le_of_height (heights p hp).2⟩) hproper heights hq hτ f a g w hf ha hg hw
    (by simpa only [mul_comm (K:ℝ)] using (div_le_iff₀ hKr).mp sig)
  exact ⟨_,prune_subset ..,D.family,D.signal,D.halfCard,D.halfSignal⟩

end
end P773Angle
