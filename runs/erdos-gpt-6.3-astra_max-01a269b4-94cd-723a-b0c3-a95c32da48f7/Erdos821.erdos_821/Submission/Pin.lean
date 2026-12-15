import Submission.CRT

/-! Resampling and removing the pins in a shifted residue pairing. -/

noncomputable section
namespace E821.Band.Pins
open Finset
open scoped ComplexConjugate

variable (b : Band) {S W V E F : Finset b.Pr}

lemma put_add (S : Finset b.Pr) (x y δ : b.Res) :
    Law.put S x y + δ = Law.put S (x + δ) (y + δ) := by
  funext p
  by_cases hp : p ∈ S <;> simp [Law.put, hp]

lemma c_shift (δ : b.Res) (f : b.Res → ℂ) :
    b.q.c (fun x => f (x + δ)) = b.q.c f := by
  unfold Law.c
  refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun x => ?_
  rw [b.q_w, b.q_w]
  rfl

lemma pin_congr {x y : b.Res} (h : ∀ p ∈ W, x p = y p) : b.pin W x = b.pin W y := by
  have he : b.hit W x ↔ b.hit W y :=
    forall_congr' fun p => forall_congr' fun hp => by rw [h p hp]
  simp only [pin, he]

lemma pin_put (h : Disjoint W S) (x y : b.Res) : b.pin W (Law.put S x y) = b.pin W x :=
  pin_congr b fun _ hp => if_neg (disjoint_left.mp h hp)

private lemma pair_dot (W V : Finset b.Pr) (δ : b.Res) (f g : b.Res → ℂ) :
    b.pair W V δ f g = b.q.dot f (fun x => ↑(b.pin W x * b.pin V (x + δ)) * g (x + δ)) := by
  simp only [pair, Law.dot, mul_left_comm (conj _)]

/-- On unpinned coordinates the averaging projection can be moved across the pairing. -/
lemma pair_P (δ : b.Res) (f g : b.Res → ℂ) (hW : Disjoint W S) (hV : Disjoint V S) :
    b.pair W V δ (b.q.P S f) g = b.pair W V δ f (b.q.P S g) := by
  rw [pair_dot, pair_dot, Law.dot_P]
  congr 1
  funext x
  simp only [Law.P, put_add, pin_put b hW, pin_put b hV, Law.c_mul]
  rw [c_shift b δ (fun y => g (Law.put S (x + δ) y))]

/-- Away from the two pins, both components must excite exactly the same primes. -/
theorem pair_part_eq_zero (δ : b.Res) (f g : b.Res → ℂ) (hEW : Disjoint E W)
    (hFV : Disjoint F V) (hne : E \ V ≠ F \ W) :
    b.pair W V δ (b.q.part E f) (b.q.part F g) = 0 := by
  by_contra h
  apply hne
  ext p
  by_cases hw : p ∈ W
  · simp [hw, disjoint_right.mp hEW hw]
  by_cases hv : p ∈ V
  · simp [hv, disjoint_right.mp hFV hv]
  have hP := pair_P b δ (b.q.part E f) (b.q.part F g) (S := {p})
    (W := W) (V := V) (by simp [hw]) (by simp [hv])
  rw [Law.P_part, Law.P_part] at hP
  by_cases he : p ∈ E <;> by_cases hf : p ∈ F <;>
    simp [he, hf, hw, hv, pair] at hP h ⊢
  · exact h hP.symm
  · exact h hP

lemma pair_empty (δ : b.Res) (f g : b.Res → ℂ) : b.pair ∅ ∅ δ f g = b.free δ f g := by
  simp [pair, free, pin, hit, cardP]

theorem free_part_eq_zero (δ : b.Res) (f g : b.Res → ℂ) (hne : E ≠ F) :
    b.free δ (b.q.part E f) (b.q.part F g) = 0 := by
  rw [← pair_empty b]
  exact pair_part_eq_zero b δ f g (by simp) (by simp) (by simpa)

lemma hit_union (W V : Finset b.Pr) (x : b.Res) :
    b.hit (W ∪ V) x ↔ b.hit W x ∧ b.hit V x := forall_mem_union

lemma pin_union (h : Disjoint W V) (x : b.Res) :
    b.pin (W ∪ V) x = b.pin W x * b.pin V x := by
  simp only [pin, hit_union, cardP, prod_union h, Nat.cast_mul]
  by_cases hw : b.hit W x <;> by_cases hv : b.hit V x <;> simp [hw, hv]

/-- A single translated pin on the union imposes both disjoint constraints. -/
lemma pin_mul_shift (δ : b.Res) (h : Disjoint W V) (x : b.Res) :
    b.pin W x * b.pin V (x + δ) = b.pin (W ∪ V) (x + Law.put V (0 : b.Res) δ) := by
  rw [pin_union b h]
  congr 1
  · exact pin_congr b fun p hp => by simp [Law.put, disjoint_left.mp h hp]
  · exact pin_congr b fun p hp => by simp [Law.put, hp]

/-- Each coordinate density has expectation one under its uniform residue law. -/
lemma pin_mean (S : Finset b.Pr) : b.q.r (b.pin S) = 1 := by
  let d (p : b.Pr) (a : ZMod p.val) : ℝ :=
    if p ∈ S then (if a = 0 then (p.val : ℝ) else 0) else 1
  have hd (x : b.Res) : b.pin S x = ∏ p, d p (x p) := by
    simp only [d, prod_ite_mem, univ_inter, prod_ite_zero, pin, hit, cardP, Nat.cast_prod]
    congr 1
  simp only [Law.r, q, Law.pi, hd, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun p a => (b.unif p).w a * d p a)]
  refine prod_eq_one fun p _ => ?_
  by_cases hp : p ∈ S
  · simp [d, hp, unif, mul_ite, (b.pr p).ne_zero]
  · simp [d, hp, Law.one]

private lemma c_ofReal (f : b.Res → ℝ) :
    b.q.c (fun x => (f x : ℂ)) = (b.q.r f : ℂ) := by
  simp only [Law.c, Law.r, Complex.ofReal_sum, Complex.ofReal_mul]

lemma c_pin_shift (S : Finset b.Pr) (δ : b.Res) (f : b.Res → ℂ)
    (hf : ∀ x y, f (Law.put S x y) = f x) :
    b.q.c (fun x => (b.pin S (x + δ) : ℂ) * f x) = b.q.c f := by
  have hm : b.q.c (fun y => (b.pin S (y + δ) : ℂ)) = 1 := by
    rw [c_shift b δ (fun y => (b.pin S y : ℂ)), c_ofReal, pin_mean, Complex.ofReal_one]
  have hp (x y : b.Res) : b.pin S (Law.put S x y) = b.pin S y :=
    pin_congr b fun _ hi => if_pos hi
  rw [← Law.c_put b.unif S (fun x => (b.pin S (x + δ) : ℂ) * f x)]
  congr 1
  funext x
  simp only [put_add, hp, hf, Law.c_mul']
  rw [hm, one_mul]

lemma c_pin_mul_pin (δ : b.Res) (f : b.Res → ℂ) (h : Disjoint W V)
    (hf : ∀ x y, f (Law.put (W ∪ V) x y) = f x) :
    b.q.c (fun x => ↑(b.pin W x * b.pin V (x + δ)) * f x) = b.q.c f := by
  simp_rw [pin_mul_shift b δ h]
  exact c_pin_shift b _ _ f hf

/-- Integrate away disjoint pins when the rest of the integrand ignores their coordinates. -/
theorem r_pin_mul_pin (δ : b.Res) (f : b.Res → ℝ) (h : Disjoint W V)
    (hf : ∀ x y, f (Law.put (W ∪ V) x y) = f x) :
    b.q.r (fun x => b.pin W x * b.pin V (x + δ) * f x) = b.q.r f := by
  apply Complex.ofReal_injective
  rw [← c_ofReal, ← c_ofReal]
  simpa only [Complex.ofReal_mul] using
    c_pin_mul_pin b δ (fun x => (f x : ℂ)) h (fun x y => by rw [hf])

lemma part_put_disjoint (h : Disjoint E S) (f : b.Res → ℂ) (x y : b.Res) :
    b.q.part E f (Law.put S x y) = b.q.part E f x := by
  have he : b.q.P S (b.q.part E f) = b.q.part E f := by
    rw [Law.P_part, if_pos h.symm]
  rw [← he, Law.P_put]

/-- In the absence of interactions with either pin, the pairing is the free correlation. -/
theorem pair_part_eq_free (δ : b.Res) (f g : b.Res → ℂ) (h : Disjoint W V)
    (hE : Disjoint E (W ∪ V)) (hF : Disjoint F (W ∪ V)) :
    b.pair W V δ (b.q.part E f) (b.q.part F g) =
      b.free δ (b.q.part E f) (b.q.part F g) := by
  unfold pair free
  refine c_pin_mul_pin b δ _ h ?_
  intro x y
  rw [put_add, part_put_disjoint b hE, part_put_disjoint b hF]

section Masks

variable {ι : Type} [Fintype ι] {s z : b.Labels ι} {l : ℕ} {δ : b.Res}

lemma primes_subset_active (s : b.Labels ι) (A : Finset ι) :
    b.primes s A ⊆ b.active s := image_mono s (subset_univ A)

/-- Cutting resets every active prime, so further resampling any of them is invisible. -/
lemma cut_put (h : S ⊆ b.active s) (l : ℕ) (f : b.Res → ℂ) (x y : b.Res) :
    b.cut l s f (Law.put S x y) = b.cut l s f x := by
  have hp : Law.put (b.active s) (Law.put S x y) 0 = Law.put (b.active s) x 0 := by
    funext p
    by_cases ha : p ∈ b.active s
    · simp [Law.put, ha]
    · simp [Law.put, ha, notMem_mono h ha]
  have hz : Law.zeros (0 : b.Res) (b.active s)ᶜ (Law.put S x y) =
      Law.zeros (0 : b.Res) (b.active s)ᶜ x := by
    apply congrArg Finset.card
    refine filter_congr fun p ha => ?_
    simp only [Law.put, if_neg (notMem_mono h (mem_compl.mp ha))]
  unfold cut
  split
  · simp only [dampS, Law.dampOn, hp, hz]
  · rfl

lemma cut_eq_mask_mul {x : b.Res} (hs : b.generic l s) (hx : b.hit (b.active s) x)
    (f : b.Res → ℂ) : b.cut l s f x = (b.mask s x : ℂ) * f x := by
  have hp : Law.put (b.active s) x 0 = x := by
    funext p
    by_cases ha : p ∈ b.active s
    · simp [Law.put, ha, hx p ha]
    · simp [Law.put, ha]
  simp [cut, hs, mask, hx, dampS, Law.dampOn, hp, zpow_neg]

variable [DecidableEq ι] {A : Finset ι}

lemma active_eq (s : b.Labels ι) (A : Finset ι) :
    b.active s = b.primes s Aᶜ ∪ b.primes s A := by
  rw [active, primes, primes, ← image_union, union_comm, union_compl]

lemma primes_compl_eq (h : b.same A s z) : b.primes s Aᶜ = b.primes z Aᶜ :=
  image_congr fun i hi => h i (mem_compl.mp hi)

lemma active_eq_of_same (h : b.same A s z) :
    b.active z = b.primes s Aᶜ ∪ b.primes z A := by
  rw [active_eq b z A, primes_compl_eq b h]

lemma active_union (h : b.same A s z) :
    b.active s ∪ b.active z = b.active s ∪ b.primes z A := by
  rw [active_eq b s A, active_eq_of_same b h, ← union_union_distrib_left, union_assoc]

lemma cardP_active_union (h : b.same A s z) (ha : b.allowed s z A) :
    b.cardP (b.active s ∪ b.active z) = b.cardP (b.active s) * b.cardP (b.primes z A) := by
  simp only [active_union b h, cardP, prod_union ha.2.symm]

/-- Pointwise, it is enough to pin the first active set and just the new labels of the second.
The shift vanishes on their common coordinates. -/
private lemma mask_pair (f g : b.Res → ℂ) (hsame : b.same A s z) (hcool : b.cool l A s z)
    (hδ : b.hit (b.primes s Aᶜ) δ) (x : b.Res) :
    ↑(b.mask s x * b.mask z (x + δ)) * (conj (f x) * g (x + δ)) *
        (b.cardP (b.active s ∪ b.active z) : ℂ) =
      ↑(b.pin (b.active s) x * b.pin (b.primes z A) (x + δ)) *
        (conj (b.cut l s f x) * b.cut l z g (x + δ)) := by
  by_cases hx : b.hit (b.active s) x
  · by_cases hv : b.hit (b.primes z A) (x + δ)
    · have hz : b.hit (b.active z) (x + δ) := by
        rw [active_eq_of_same b hsame, hit_union]
        refine ⟨fun p hp => ?_, hv⟩
        rw [Pi.add_apply, hx p (primes_subset_active b s Aᶜ hp), hδ p hp, add_zero]
      rw [cut_eq_mask_mul b hcool.1 hx, cut_eq_mask_mul b hcool.2.1 hz,
        pin, if_pos hx, pin, if_pos hv, cardP_active_union b hsame hcool.2.2]
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul, map_mul,
        Complex.conj_ofReal]
      ac_rfl
    · have hz : ¬ b.hit (b.active z) (x + δ) := by
        rw [active_eq_of_same b hsame, hit_union]
        exact fun h => hv h.2
      simp [mask, pin, hz, hv]
  · simp [mask, pin, hx]

/-- Normalizing both masks by the size of the active union leaves only the two changed pins.
The common pin is independent of the cut functions and has mass one. -/
theorem rawpair_mul_cardP (f g : b.Res → ℂ) (hsame : b.same A s z) (hcool : b.cool l A s z)
    (hδ : b.hit (b.primes s Aᶜ) δ) :
    b.rawpair s z δ f g * (b.cardP (b.active s ∪ b.active z) : ℂ) =
      b.pair (b.primes s A) (b.primes z A) δ (b.cut l s f) (b.cut l z g) := by
  let C := b.primes s Aᶜ
  have hCs : C ⊆ b.active s := primes_subset_active b s Aᶜ
  have hCz : C ⊆ b.active z := by rw [active_eq_of_same b hsame]; exact subset_union_left
  have hW : Disjoint (b.primes s A) C := hcool.2.2.1.mono_right hCz
  have hV : Disjoint (b.primes z A) C := hcool.2.2.2.mono_right hCs
  let H (x : b.Res) := ↑(b.pin (b.primes s A) x * b.pin (b.primes z A) (x + δ)) *
    (conj (b.cut l s f x) * b.cut l z g (x + δ))
  have hH (x y : b.Res) : H (Law.put C x y) = H x := by
    simp only [H, put_add, pin_put b hW, pin_put b hV, cut_put b hCs, cut_put b hCz]
  have hi : b.q.c (fun x => (b.pin C x : ℂ) * H x) = b.q.c H := by
    simpa only [add_zero] using c_pin_shift b C 0 H hH
  unfold rawpair pair
  rw [← Law.c_mul']
  refine Eq.trans ?_ hi
  congr 1
  funext x
  rw [mask_pair b f g hsame hcool hδ x, active_eq b s A, pin_union b hW.symm]
  simp only [H, Complex.ofReal_mul, mul_assoc]

end Masks
end E821.Band.Pins
