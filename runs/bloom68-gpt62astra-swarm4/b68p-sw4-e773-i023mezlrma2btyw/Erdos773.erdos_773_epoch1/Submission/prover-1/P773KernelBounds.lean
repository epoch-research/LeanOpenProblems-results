import Submission.P773Kernel

/-!
# Multiplicity, truncation and two fixed coordinates of the native kernel

The samples are the ordered triples `(π,τ,α)` of `P773Kernel.law`, with its
original `#S²` normalization. No distribution of prime representatives in angle
or residue classes is used. The two-slot estimate even holds without cropping
the other two slots to `rootI N`.
-/

namespace P773KernelBounds
open P773Kernel Finset Filter
open scoped ComplexConjugate
noncomputable section

/-- One representative per rational prime norm in `[P,4P)`, congruent to 1 mod 4. -/
structure Shell (P : ℕ) (S : Finset G) : Prop where
  prime : ∀ π ∈ S, (num π).Prime
  lo : ∀ π ∈ S, P ≤ num π
  hi : ∀ π ∈ S, num π < 4 * P
  mod4 : ∀ π ∈ S, num π % 4 = 1
  inj : Set.InjOn num (S : Set G)

variable {P N : ℕ} {S : Finset G} {π τ : G}

@[simp] theorem num_mul (a b : G) : num (a*b) = num a * num b := by
  simp [num, Int.natAbs_mul]

@[simp] theorem num_star (b : G) : num (star b) = num b := by simp [num]

@[simp] theorem num_beta (π τ : G) : num (beta π τ) = num π * num τ := by simp [beta]

theorem num_eq_sq_add_sq (b : G) : num b = b.re.natAbs^2 + b.im.natAbs^2 := by
  simp only [num, GaussianInt.natAbs_norm_eq, sq]

theorem Shell.num_beta_le (h : Shell P S) (hp : π ∈ S) (ht : τ ∈ S) :
    num (beta π τ) ≤ 16 * P^2 := calc
  _ = num π * num τ := num_beta ..
  _ ≤ (4*P)*(4*P) := Nat.mul_le_mul (h.hi _ hp).le (h.hi _ ht).le
  _ = _ := by ring

/-- Exactly the nondegeneracies used in the line count. -/
structure Regular (b : G) : Prop where
  re_ne : b.re ≠ 0
  im_ne : b.im ≠ 0
  distinct : b.re.natAbs ≠ b.im.natAbs

theorem beta_geometry (h : Shell P S) (hp : π ∈ S) (ht : τ ∈ S) (hne : π ≠ τ) :
    Squarefree (num (beta π τ)) ∧ ¬IsSquare (num (beta π τ)) ∧ Regular (beta π τ) := by
  let b := beta π τ
  have e : num b = num π * num τ := num_beta ..
  have pp := h.prime _ hp
  have pt := h.prime _ ht
  have sf : Squarefree (num b) := by
    rw [e, Nat.squarefree_mul ((Nat.coprime_primes pp pt).mpr (fun he => hne (h.inj hp ht he)))]
    exact ⟨pp.prime.squarefree, pt.prime.squarefree⟩
  have ns : ¬ IsSquare (num b) := by
    rintro ⟨x,hx⟩
    have hu := Nat.isUnit_iff.mp (sf x (hx ▸ dvd_refl _))
    rw [hu, one_mul, e] at hx
    have hlarge := Nat.mul_le_mul pp.two_le pt.two_le
    omega
  have hm : num b % 4 = 1 := by rw [e, Nat.mul_mod, h.mod4 _ hp, h.mod4 _ ht]
  refine ⟨sf, ns, ?_⟩
  change Regular b
  refine ⟨fun h0 => ns ⟨b.im.natAbs, ?_⟩, fun h0 => ns ⟨b.re.natAbs, ?_⟩, fun he => ?_⟩
  · simp [num_eq_sq_add_sq, h0, sq]
  · simp [num_eq_sq_add_sq, h0, sq]
  · rw [num_eq_sq_add_sq, he] at hm; omega

/-- Already the rational norm product identifies the unordered pair of labels. -/
theorem pair_eq_or_swap (h : Shell P S) {p q u v : G} (hp : p ∈ S) (hq : q ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (he : num (beta p q) = num (beta u v)) :
    (p,q) = (u,v) ∨ (p,q) = (v,u) := by
  simp only [num_beta] at he
  have hd : num p ∣ num u * num v := he ▸ dvd_mul_right ..
  rcases (h.prime _ hp).dvd_mul.mp hd with h₁ | h₂
  · have ep := (Nat.prime_dvd_prime_iff_eq (h.prime _ hp) (h.prime _ hu)).mp h₁
    rw [← ep] at he
    exact Or.inl (Prod.ext (h.inj hp hu ep) (h.inj hq hv (mul_left_cancel₀ (h.prime _ hp).ne_zero he)))
  · have ep := (Nat.prime_dvd_prime_iff_eq (h.prime _ hp) (h.prime _ hv)).mp h₂
    rw [mul_comm (num u), ← ep] at he
    exact Or.inr (Prod.ext (h.inj hp hv ep) (h.inj hq hu (mul_left_cancel₀ (h.prime _ hp).ne_zero he)))

/-- At most two actual ordered off-diagonal pairs give any specified Gaussian label. -/
theorem card_beta_fiber_le_two (h : Shell P S) (b : G) :
    (S.offDiag.filter fun r => beta r.1 r.2 = b).card ≤ 2 := by
  let T := S.offDiag.filter fun r => beta r.1 r.2 = b
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with he | ⟨⟨u,v⟩, hv⟩
  · simp [he]
  refine (card_le_card (t := {(u,v),(v,u)}) ?_).trans card_le_two
  rintro ⟨p,q⟩ hp
  obtain ⟨h₁,e₁⟩ := mem_filter.mp hp
  obtain ⟨h₂,e₂⟩ := mem_filter.mp hv
  obtain ⟨hp,hq,_⟩ := mem_offDiag.mp h₁
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp h₂
  simpa only [mem_insert, mem_singleton] using pair_eq_or_swap h hp hq hu hv (congrArg num (e₁.trans e₂.symm))

/-- `(right endpoint?, imaginary coordinate?)`; coordinates are signed integers. -/
abbrev Slot := Bool × Bool

def coord (v : Bool) (z : G) : ℤ := if v then z.im else z.re

def slot (i : Slot) (z w : G) : ℤ := coord i.2 (if i.1 then w else z)

theorem fourGood_iff (z w : G) : fourGood z w ↔
    (∀ i, slot i z w ≠ 0) ∧ (∀ i j, i ≠ j → (slot i z w).natAbs ≠ (slot j z w).natAbs) := by
  simp [fourGood, Prod.forall, Bool.forall_bool, slot, coord]
  grind

private def row (b : G) : Slot → ℤ × ℤ
  | (false,false) => (b.re,-b.im)
  | (false,true) => (b.im,b.re)
  | (true,false) => (b.re,b.im)
  | (true,true) => (-b.im,b.re)

private def dot (k : ℤ × ℤ) (a : G) := k.1*a.re + k.2*a.im

private lemma slot_eq_dot (a b : G) (i : Slot) : slot i (a*b) (a*star b) = dot (row b i) a := by
  rcases i with ⟨s,v⟩; cases s <;> cases v <;> simp [slot, coord, dot, row] <;> ring

private lemma row_ne_zero {b : G} (hb : Regular b) (i : Slot) : row b i ≠ 0 := by
  rcases i with ⟨s,v⟩; cases s <;> cases v <;> simp [row, Prod.ext_iff, hb.re_ne, hb.im_ne]

private lemma row_separate {b : G} (hb : Regular b) {i j : Slot} (hij : i ≠ j) :
    row b i ≠ row b j ∧ row b i ≠ -row b j := by
  have h₁ := hb.re_ne
  have h₂ := hb.im_ne
  have h₃ := not_or.mp (mt Int.natAbs_eq_natAbs_iff.mpr hb.distinct)
  rcases i with ⟨s,v⟩; rcases j with ⟨t,u⟩
  cases s <;> cases v <;> cases t <;> cases u <;>
    simp [row, Prod.ext_iff] at hij ⊢ <;> omega

/-- A zero normal is discarded rather than counted as a whole plane. On a proper
line one of the two coordinate projections is injective. -/
private def line (R : ℝ) (k : ℤ × ℤ) : Finset G :=
  (P773PivotGrid.box R).filter fun a => k ≠ 0 ∧ dot k a = 0

private lemma card_line {R : ℝ} (hR : 0 ≤ R) (k : ℤ × ℤ) :
    ((line R k).card : ℝ) ≤ 2*R+1 := by
  let I : Finset ℤ := Icc (-⌊R⌋) ⌊R⌋
  have memI {x : ℤ} (hx : |(x:ℝ)| ≤ R) : x ∈ I := by
    have hx' := abs_le.mp hx
    have hneg : ((-x : ℤ) : ℝ) ≤ R := by push_cast; linarith
    exact mem_Icc.mpr ⟨by have := Int.le_floor.mpr hneg; omega, Int.le_floor.mpr hx'.2⟩
  have hc : (line R k).card ≤ I.card := by
    by_cases hk : k.2 = 0
    · apply card_le_card_of_injOn (fun a : G => a.im)
      · exact fun _ ha => memI (P773PivotGrid.mem_box.mp (mem_filter.mp ha).1).2
      · intro a ha b hb he
        have hn : k.1 ≠ 0 := fun h => (mem_filter.mp ha).2.1 (Prod.ext h hk)
        apply Zsqrtd.ext _ he
        apply mul_left_cancel₀ hn
        simpa [dot, hk] using ((mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm)
    · apply card_le_card_of_injOn (fun a : G => a.re)
      · exact fun _ ha => memI (P773PivotGrid.mem_box.mp (mem_filter.mp ha).1).1
      · intro a ha b hb he
        change a.re = b.re at he
        have h := (mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm
        change dot k a = dot k b at h
        simp only [dot, he, add_right_inj] at h
        exact Zsqrtd.ext he (mul_left_cancel₀ hk h)
  apply (show ((line R k).card : ℝ) ≤ I.card by exact_mod_cast hc).trans
  have hh := Int.floor_nonneg.mpr hR
  rw [show I.card = (⌊R⌋ + 1 - -⌊R⌋).toNat from Int.card_Icc ..,
    ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast; linarith [Int.floor_le R]

private abbrev Event := Slot × Option (Bool × Slot)

private def normal (b : G) : Event → ℤ × ℤ
  | (i,none) => row b i
  | (i,some (neg,j)) => row b i - (if neg then -row b j else row b j)

/-- The exact set removed by `raw ... true`. -/
def badAlpha (P N : ℕ) (b : G) : Finset G := by
  classical exact (alphaBox P N).filter fun a => ¬fourGood (a*b) (a*star b)

/-- Four zero tests and signed pairwise coincidences are covered by finitely
many *proper* homogeneous linear slices. This uses only regularity of `b`. -/
theorem card_badAlpha_le (P N : ℕ) {b : G} (hb : Regular b) :
    ((badAlpha P N b).card : ℝ) ≤ 36*(4*(N:ℝ)/P+1) := by
  classical
  let R : ℝ := 2*(N:ℝ)/P
  let L (e : Event) := line R (normal b e)
  have sub : badAlpha P N b ⊆ univ.biUnion L := by
    intro a ha
    obtain ⟨hbox,hbad⟩ := mem_filter.mp ha
    change ¬fourGood (a*b) (a*star b) at hbad
    rw [fourGood_iff] at hbad
    apply mem_biUnion.mpr
    rcases not_and_or.mp hbad with hz | he
    · push Not at hz
      obtain ⟨i,hi⟩ := hz
      exact ⟨(i,none), mem_univ _, mem_filter.mpr ⟨hbox, row_ne_zero hb i, (slot_eq_dot a b i) ▸ hi⟩⟩
    · push Not at he
      obtain ⟨i,j,hij,he⟩ := he
      simp only [slot_eq_dot] at he
      rcases Int.natAbs_eq_natAbs_iff.mp he with hpos | hneg
      · refine ⟨(i,some (false,j)), mem_univ _, mem_filter.mpr ⟨hbox,
          sub_ne_zero.mpr (row_separate hb hij).1, ?_⟩⟩
        dsimp [normal, dot] at hpos ⊢
        linear_combination hpos
      · refine ⟨(i,some (true,j)), mem_univ _, mem_filter.mpr ⟨hbox,
          sub_ne_zero.mpr (row_separate hb hij).2, ?_⟩⟩
        dsimp [normal, dot] at hneg ⊢
        linear_combination hneg
  calc
    _ ≤ ((univ.biUnion L).card : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ ∑ e : Event, ((L e).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := univ) (t := L))
    _ ≤ ∑ _ : Event, (2*R+1) := sum_le_sum fun _ _ => card_line (by dsimp [R]; positivity) _
    _ = _ := by simp [R, Fintype.card_prod, Fintype.card_option]; ring

/-- Exact error before taking absolute values. -/
theorem raw_sub_trunc (P N : ℕ) (b : G) (F H : PFn) :
    raw P N false b F H - raw P N true b F H =
      (num b : ℂ)/N^2 * ∑ a ∈ badAlpha P N b, F (a*b) * conj (H (a*star b)) := by
  classical
  unfold raw
  rw [← mul_sub, ← sum_sub_distrib, badAlpha, sum_filter]
  congr 1; apply sum_congr rfl; intro a _
  by_cases hg : fourGood (a*b) (a*star b) <;> simp [hg]

private lemma norm_raw_diff_le (P N : ℕ) (b : G) (F H : PFn) {B : ℝ}
    (hb : ∀ z w, ‖F z‖ * ‖H w‖ ≤ B) :
    ‖raw P N true b F H - raw P N false b F H‖ ≤
      ((num b : ℝ)/N^2) * ((badAlpha P N b).card * B) := by
  rw [norm_sub_rev, raw_sub_trunc, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sum_const, nsmul_eq_mul] using norm_sum_le_of_le (badAlpha P N b)
    (f := fun a => F (a*b) * conj (H (a*star b))) (n := fun _ => B)
    (fun a _ => by simpa only [norm_mul, Complex.norm_conj] using hb (a*b) (a*star b))

private lemma norm_raw_le (P N : ℕ) (flag : Bool) (b : G) (F H : PFn) {B : ℝ}
    (hb : ∀ z w, ‖F z‖ * ‖H w‖ ≤ B) :
    ‖raw P N flag b F H‖ ≤ ((num b : ℝ)/N^2) * ((alphaBox P N).card * B) := by
  classical
  rw [raw, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le_of_le _ (n := fun _ => B) ?_).trans_eq (by simp)
  intro a _; split_ifs
  · simpa only [norm_zero] using (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb 0 0)
  · simpa only [norm_mul, Complex.norm_conj] using hb (a*b) (a*star b)

theorem raw_truncation_le (h : Shell P S) (hP : 0 < P) (hPN : P ≤ N)
    (hp : π ∈ S) (ht : τ ∈ S) (hne : π ≠ τ) (F H : PFn) {B : ℝ}
    (hb : ∀ z w, ‖F z‖ * ‖H w‖ ≤ B) :
    ‖raw P N true (beta π τ) F H - raw P N false (beta π τ) F H‖ ≤
      2880 * ((P : ℝ)/N) * B := by
  have hp' : (0:ℝ) < P := by exact_mod_cast hP
  have hn' : (0:ℝ) < N := by exact_mod_cast hP.trans_le hPN
  have hB := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb 0 0)
  have hK : (1:ℝ) ≤ N/P := (one_le_div hp').mpr (by exact_mod_cast hPN)
  have hc := card_badAlpha_le P N (beta_geometry h hp ht hne).2.2
  rw [mul_div_assoc] at hc
  have hc' : ((badAlpha P N (beta π τ)).card : ℝ) ≤ 180*((N:ℝ)/P) := by linarith
  apply (norm_raw_diff_le P N _ F H hb).trans
  calc
    _ ≤ (16*(P:ℝ)^2/N^2) * (180*((N:ℝ)/P)*B) := by gcongr; exact_mod_cast h.num_beta_le hp ht
    _ = _ := by field_simp; ring

/-- Uniform bound for a whole pair, valid also on the diagonal and for either flag. -/
theorem raw_shell_le (h : Shell P S) (hP : 0 < P) (hPN : P ≤ N)
    (hp : π ∈ S) (ht : τ ∈ S) (flag : Bool) (F H : PFn) {B : ℝ}
    (hb : ∀ z w, ‖F z‖ * ‖H w‖ ≤ B) : ‖raw P N flag (beta π τ) F H‖ ≤ 400*B := by
  have hp' : (0:ℝ) < P := by exact_mod_cast hP
  have hn' : (0:ℝ) < N := by exact_mod_cast hP.trans_le hPN
  have hB := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb 0 0)
  have hK : (1:ℝ) ≤ N/P := (one_le_div hp').mpr (by exact_mod_cast hPN)
  have hc : ((alphaBox P N).card : ℝ) ≤ (5*((N:ℝ)/P))^2 :=
    (P773PivotGrid.card_box (by positivity : (0:ℝ) ≤ 2*(N:ℝ)/P)).trans
      (pow_le_pow_left₀ (by positivity) (by rw [mul_div_assoc]; linarith) _)
  apply (norm_raw_le P N flag _ F H hb).trans
  calc
    _ ≤ (16*(P:ℝ)^2/N^2) * ((5*((N:ℝ)/P))^2 * B) := by gcongr; exact_mod_cast h.num_beta_le hp ht
    _ = _ := by field_simp; ring

private lemma norm_erase_average_le (S : Finset G) (f : G → G → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ π ∈ S, ∀ τ ∈ S.erase π, ‖f π τ‖ ≤ D) :
    ‖(∑ π ∈ S, ∑ τ ∈ S.erase π, f π τ)/(S.card : ℂ)^2‖ ≤ D := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hD
  have hm : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _π ∈ S, (S.card:ℝ)*D := by
      apply norm_sum_le_of_le
      intro π hp
      apply (norm_sum_le_of_le _ (hf π hp)).trans
      simpa only [sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right
        (show ((S.erase π).card:ℝ) ≤ S.card by exact_mod_cast card_le_card (erase_subset π S)) hD
    _ = _ := by simp; ring

/-- `true` versus `false` in the compiled law, normalized by *all* ordered pairs. -/
theorem law_truncation_le (h : Shell P S) (hP : 0 < P) (hPN : P ≤ N)
    (F H : PFn) {B : ℝ} (hb : ∀ z w, ‖F z‖ * ‖H w‖ ≤ B) :
    ‖law P N S true F H - law P N S false F H‖ ≤ 2880 * ((P:ℝ)/N) * B := by
  have hB := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb 0 0)
  unfold law
  simp only [← sub_div, ← sum_sub_distrib]
  exact norm_erase_average_le _ _ (by positivity) fun π hp τ ht =>
    raw_truncation_le h hP hPN hp (mem_of_mem_erase ht) (ne_of_mem_erase ht).symm F H hb

/-- Version including the `π=τ` terms but with exactly the same denominator. -/
def fullLaw (P N : ℕ) (S : Finset G) (flag : Bool) (F H : PFn) : ℂ :=
  (∑ π ∈ S, ∑ τ ∈ S, raw P N flag (beta π τ) F H)/(S.card : ℂ)^2

theorem fullLaw_sub_law (P N : ℕ) (S : Finset G) (flag : Bool) (F H : PFn) :
    fullLaw P N S flag F H - law P N S flag F H =
    (∑ π ∈ S, raw P N flag (beta π π) F H)/(S.card : ℂ)^2 := by
  rw [fullLaw, law, ← sub_div, ← sum_sub_distrib]
  congr 1; apply sum_congr rfl; intro π hp
  exact sub_eq_iff_eq_add'.mpr (S.sum_erase_add _ hp).symm

theorem diagonal_error_le (h : Shell P S) (hP : 0 < P) (hPN : P ≤ N)
    (flag : Bool) (F H : PFn) {B : ℝ} (hb : ∀ z w, ‖F z‖ * ‖H w‖ ≤ B) :
    ‖fullLaw P N S flag F H - law P N S flag F H‖ ≤ 400*B/(S.card:ℝ) := by
  rw [fullLaw_sub_law, norm_div, norm_pow, Complex.norm_natCast]
  have hs : ‖∑ π ∈ S, raw P N flag (beta π π) F H‖ ≤ (S.card:ℝ)*(400*B) := by
    simpa only [sum_const, nsmul_eq_mul] using norm_sum_le_of_le S
      (fun π hp => raw_shell_le h hP hPN hp hp flag F H hb)
  calc
    _ ≤ (S.card:ℝ)*(400*B)/(S.card:ℝ)^2 := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by by_cases hz : (S.card:ℝ) = 0 <;> simp [hz, sq, mul_div_mul_left, mul_comm]

/-- Only bounds on the closed root interval matter for the scalar form. -/
def BoundedOnRoots (N : ℕ) (f : SFn) (A : ℝ) := ∀ x ∈ rootI N, ‖f x‖ ≤ A

lemma norm_crop_le {f : SFn} {A : ℝ} (hf : BoundedOnRoots N f A) (x : ℤ) : ‖crop N f x‖ ≤ A := by
  have hA := (norm_nonneg _).trans (hf 0 (by simp [rootI]))
  by_cases hx : x ∈ rootI N
  · simpa only [crop, if_pos hx] using hf _ hx
  · simpa only [crop, if_neg hx, norm_zero] using hA

lemma norm_tensor_le {f g : SFn} {A B : ℝ} (hf : BoundedOnRoots N f A) (hg : BoundedOnRoots N g B)
    (z : G) : ‖tensor N f g z‖ ≤ A*B := by
  rw [tensor, norm_mul]
  exact mul_le_mul (norm_crop_le hf _) (norm_crop_le hg _) (norm_nonneg _) ((norm_nonneg _).trans (norm_crop_le hf 0))

theorem form_truncation_le (h : Shell P S) (hP : 0 < P) (hPN : P ≤ N) {f g v w : SFn}
    {A B C D : ℝ} (hf : BoundedOnRoots N f A) (hg : BoundedOnRoots N g B)
    (hv : BoundedOnRoots N v C) (hw : BoundedOnRoots N w D) :
    ‖form P N S true f g v w - form P N S false f g v w‖ ≤ 2880*((P:ℝ)/N)*((A*B)*(C*D)) :=
  law_truncation_le h hP hPN _ _ (fun z u => mul_le_mul (norm_tensor_le hf hg z)
    (norm_tensor_le hv hw u) (norm_nonneg _) ((norm_nonneg _).trans (norm_tensor_le hf hg z)))

/-- At the requested scale the two error terms have different normalizations. -/
theorem truncation_diagonal_pow32 (h : Shell P S) (hP : 0 < P) (F H : PFn) {B : ℝ}
    (hb : ∀ z w, ‖F z‖ * ‖H w‖ ≤ B) :
    ‖law P (P^32) S true F H - fullLaw P (P^32) S false F H‖ ≤
    2880*((P:ℝ)/(P^32:ℕ))*B + 400*B/S.card := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (law P (P^32) S false F H) _).trans
  rw [norm_sub_rev (law _ _ _ false _ _) (fullLaw ..)]
  exact add_le_add (law_truncation_le h hP (Nat.le_pow (by decide)) F H hb)
    (diagonal_error_le h hP (Nat.le_pow (by decide)) false F H hb)

/-! ## A record expansion with exactly the gates of the compiled law -/

abbrev Record := (G × G) × G

def factor (side : Bool) (l : G × G) : G :=
  if side then star (beta l.1 l.2) else beta l.1 l.2

def point (side : Bool) (r : Record) : G := r.2 * factor side r.1

def root (i : Slot) (r : Record) : ℤ := coord i.2 (point i.1 r)

def records (P N : ℕ) (S : Finset G) : Finset Record := by
  classical exact (S.offDiag ×ˢ alphaBox P N).filter fun r => fourGood (point false r) (point true r)

@[simp] theorem mem_records {r : Record} : r ∈ records P N S ↔
    (r.1.1 ∈ S ∧ r.1.2 ∈ S ∧ r.1.1 ≠ r.1.2) ∧ r.2 ∈ alphaBox P N ∧
    fourGood (point false r) (point true r) := by
  classical simp only [records, mem_filter, mem_product, mem_offDiag, and_assoc]

theorem num_point (s : Bool) (r : Record) : num (point s r) = num r.2 * (num r.1.1 * num r.1.2) := by
  cases s <;> simp [point, factor]

lemma root_eq_slot (i : Slot) (r : Record) : root i r = slot i (point false r) (point true r) := by
  rcases i with ⟨s,u⟩; cases s <;> rfl

lemma root_ne_zero_of_mem {r : Record} (hr : r ∈ records P N S) (i : Slot) : root i r ≠ 0 := by
  rw [root_eq_slot]; exact ((fourGood_iff ..).mp (mem_records.mp hr).2.2).1 i

lemma roots_distinct_of_mem {r : Record} (hr : r ∈ records P N S) {i j : Slot} (hne : i ≠ j) :
    (root i r).natAbs ≠ (root j r).natAbs := by
  rw [root_eq_slot, root_eq_slot]; exact ((fourGood_iff ..).mp (mem_records.mp hr).2.2).2 i j hne

private lemma sum_offDiag_fn {E : Type*} [AddCommMonoid E] (S : Finset G) (f : G × G → E) :
    ∑ l ∈ S.offDiag, f l = ∑ p ∈ S, ∑ q ∈ S.erase p, f (p,q) := by
  classical
  have e : S.offDiag = (S ×ˢ S).filter fun l => l.1 ≠ l.2 := by
    ext l; simp only [mem_offDiag, mem_product, mem_filter, and_assoc]
  rw [e, sum_filter, sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [← filter_ne, sum_filter]

open Classical in
/-- This reindexing keeps distinct representations of the same output as distinct samples. -/
theorem sum_records {E : Type*} [AddCommMonoid E] (P N : ℕ) (S : Finset G) (W : Record → E) :
    ∑ r ∈ records P N S, W r = ∑ p ∈ S, ∑ q ∈ S.erase p, ∑ a ∈ alphaBox P N,
    if fourGood (a*beta p q) (a*star (beta p q)) then W ((p,q),a) else 0 := by
  classical
  rw [records, sum_filter, sum_product, sum_offDiag_fn]; rfl

/-- In particular the abstract record cap below applies to the original `law true`,
not a model counting root configurations without their weights. -/
theorem law_true_eq_records (P N : ℕ) (S : Finset G) (F H : PFn) :
    law P N S true F H = (∑ r ∈ records P N S, (num (beta r.1.1 r.1.2):ℂ) *
      (F (point false r) * conj (H (point true r)))) / ((N:ℂ)^2 * (S.card:ℂ)^2) := by
  classical
  rw [law, ← div_div, sum_records]
  congr 1; rw [sum_div]; apply sum_congr rfl; intro p _; rw [sum_div]
  apply sum_congr rfl; intro q _
  rw [raw, mul_sum, sum_div]; apply sum_congr rfl; intro a _
  by_cases hg : fourGood (a*beta p q) (a*star (beta p q)) <;> simp [hg, point, factor]; ring

private lemma cast_num (z : G) : (num z : ℝ) = (z.re:ℝ)^2 + (z.im:ℝ)^2 := by
  rw [num, GaussianInt.natCast_natAbs_norm, Zsqrtd.norm]; push_cast; ring

/-- Even without the optional tensor crops the squared radius of either side is
at most `128N²`; the `P²` label weight cancels the square of the box dilation. -/
theorem num_point_le (h : Shell P S) {r : Record} (hr : r ∈ records P N S) (s : Bool) :
    num (point s r) ≤ 128*N^2 := by
  obtain ⟨⟨hp,ht,_⟩,ha,_⟩ := mem_records.mp hr
  have hP : 0 < P := by have := h.hi _ hp; omega
  have hp' : (P:ℝ) ≠ 0 := by positivity
  let R := 2*(N:ℝ)/P
  obtain ⟨hx,hy⟩ := P773PivotGrid.mem_box.mp ha
  have sqb {x : ℝ} (hh : |x| ≤ R) : x^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hh 2
  have hA : (num r.2:ℝ) ≤ 2*R^2 := by rw [cast_num]; linarith only [sqb hx, sqb hy]
  have hB : (num (beta r.1.1 r.1.2):ℝ) ≤ 16*(P:ℝ)^2 := by exact_mod_cast h.num_beta_le hp ht
  suffices h' : (num (point s r):ℝ) ≤ 128*(N:ℝ)^2 by exact_mod_cast h'
  rw [num_point, ← num_beta, Nat.cast_mul]
  calc
    _ ≤ (2*R^2)*(16*(P:ℝ)^2) := mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)
    _ = _ := by dsimp [R]; field_simp; ring

/-! ## Fiber sizes with the Gaussian representatives still attached -/

/-- A nonzero complete side and the ordered rational norm labels determine `α`. -/
theorem record_eq_of_label_point (h : Shell P S) {r t : Record}
    (hr : r ∈ records P N S) (ht : t ∈ records P N S) (s : Bool)
    (hl : (num r.1.1,num r.1.2) = (num t.1.1,num t.1.2)) (he : point s r = point s t) : r = t := by
  have er := (mem_records.mp hr).1
  have et := (mem_records.mp ht).1
  have el : r.1 = t.1 := Prod.ext (h.inj er.1 et.1 (congrArg Prod.fst hl))
    (h.inj er.2.1 et.2.1 (congrArg Prod.snd hl))
  have hn : point s r ≠ 0 := by
    intro hz; apply root_ne_zero_of_mem hr (s,false); simpa [root,coord] using congrArg Zsqrtd.re hz
  have hf : factor s r.1 ≠ 0 := right_ne_zero_of_mul hn
  unfold point at he
  rw [← el] at he
  exact Prod.ext el (mul_right_cancel₀ hf he)

/-- Both rational labels divide the squared norm of either endpoint. -/
theorem labels_mem_divisors {r : Record} (hr : r ∈ records P N S) (s : Bool) :
    let m := num (point s r)
    (num r.1.1,num r.1.2) ∈ m.divisors ×ˢ m.divisors := by
  have hn : num (point s r) ≠ 0 := by
    intro h
    have hz := GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp h)
    apply root_ne_zero_of_mem hr (s,false); simpa [root,coord] using congrArg Zsqrtd.re hz
  simp only [mem_product, Nat.mem_divisors]
  refine ⟨⟨?_,hn⟩,⟨?_,hn⟩⟩
  · rw [num_point]; exact ⟨num r.2 * num r.1.2, by ac_rfl⟩
  · rw [num_point]; exact ⟨num r.2 * num r.1.1, by ac_rfl⟩

/-- Same-side multiplicity on *any* subcollection of the true-law records. -/
theorem card_fixed_point_le (h : Shell P S) {T : Finset Record} (hT : T ⊆ records P N S)
    (s : Bool) {z : G} (hf : ∀ r ∈ T, point s r = z) : T.card ≤ (num z).divisors.card^2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun r : Record => (num r.1.1,num r.1.2))
  · exact fun r hr => (hf r hr) ▸ labels_mem_divisors (hT hr) s
  · exact fun r hr t ht hl => record_eq_of_label_point h (hT hr) (hT ht) s hl ((hf r hr).trans (hf t ht).symm)

/-- Difference-of-squares fiber: `b-d` is a signed divisor of `k`; division
recovers `b+d`. The nonzero hypothesis is essential. -/
theorem card_sqDiff_le {k : ℤ} (hk : k ≠ 0) (T : Finset (ℤ × ℤ))
    (hf : ∀ t ∈ T, t.1^2 - t.2^2 = k) : T.card ≤ 2*k.natAbs.divisors.card := by
  have fac (t) (ht : t ∈ T) : (t.1-t.2)*(t.1+t.2) = k := by rw [← hf t ht]; ring
  have hc : k.divisors.card = 2*k.natAbs.divisors.card := by
    simp only [Int.divisors, card_disjUnion, card_map, two_mul]
  rw [← hc]; apply card_le_card_of_injOn (fun t : ℤ × ℤ => t.1-t.2)
  · exact fun t ht => Int.mem_divisors.mpr ⟨⟨t.1+t.2,(fac t ht).symm⟩,hk⟩
  · intro t ht u hu he
    have hn := left_ne_zero_of_mul ((fac t ht).symm ▸ hk)
    have h := (fac t ht).trans (fac u hu).symm
    change t.1-t.2 = u.1-u.2 at he
    rw [← he] at h
    have := mul_left_cancel₀ hn h
    exact Prod.ext (by omega) (by omega)

/-- Largest divisor count needed anywhere in the *uncropped* alpha grid. -/
def tauMax (N : ℕ) : ℕ := (range (128*N^2+1)).sup fun m => m.divisors.card

theorem le_tauMax {m N : ℕ} (hm : m ≤ 128*N^2) : m.divisors.card ≤ tauMax N :=
  le_sup (f := fun m : ℕ => m.divisors.card) (mem_range.mpr (by omega))

private lemma coord_ext {v : Bool} {z w : G} (h₁ : coord v z = coord v w)
    (h₂ : coord (!v) z = coord (!v) w) : z = w := by
  cases v
  · exact Zsqrtd.ext h₁ h₂
  · exact Zsqrtd.ext h₂ h₁

private lemma num_coord_sq (v : Bool) (z : G) : (num z : ℤ) = (coord v z)^2 + (coord (!v) z)^2 := by
  rw [num_eq_sq_add_sq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
  cases v <;> simp [coord, add_comm]

private def PointCap (P N : ℕ) (S : Finset G) (D : ℕ) : Prop :=
  ∀ (T : Finset Record), T ⊆ records P N S → ∀ (s : Bool) (z : G), (∀ r ∈ T, point s r = z) → T.card ≤ D

private lemma pointCap_tau (h : Shell P S) : PointCap P N S ((tauMax N)^2) := by
  intro T hT s z hf
  rcases T.eq_empty_or_nonempty with he | ⟨r,hr⟩
  · simp [he]
  have hn := num_point_le h (hT hr) s
  rw [hf r hr] at hn
  exact (card_fixed_point_le h hT s hf).trans (Nat.pow_le_pow_left (le_tauMax hn) 2)

/-- Fix one signed coordinate on each side. First count the missing roots by
`(b-d)(b+d)=c²-a²`, then count ordered labels and multipliers over a fixed side. -/
private lemma card_opposite_of_point {D : ℕ} (hD : PointCap P N S D) {T : Finset Record} (hT : T ⊆ records P N S)
    (u v : Bool) {x y : ℤ} (hxy : x.natAbs ≠ y.natAbs)
    (hf : ∀ r ∈ T, root (false,u) r = x ∧ root (true,v) r = y) :
    T.card ≤ 2*(y^2-x^2).natAbs.divisors.card*D := by
  let holes (r : Record) := (coord (!u) (point false r), coord (!v) (point true r))
  have him : (T.image holes).card ≤ 2*(y^2-x^2).natAbs.divisors.card := by
    apply card_sqDiff_le (sub_ne_zero.mpr fun he => hxy (Int.natAbs_eq_iff_sq_eq.mpr he.symm))
    intro t ht; obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    have he : (num (point false r) : ℤ) = num (point true r) := by rw [num_point, num_point]
    rw [num_coord_sq u, num_coord_sq v] at he
    obtain ⟨hx,hy⟩ := hf r hr
    change coord u (point false r) = x at hx
    change coord v (point true r) = y at hy
    rw [hx,hy] at he; dsimp only [holes]; omega
  have hfib (t : ℤ × ℤ) (ht : t ∈ T.image holes) : (T.filter fun r => holes r = t).card ≤ D := by
    obtain ⟨r,hr,e⟩ := mem_image.mp ht
    apply hD _ ((filter_subset ..).trans hT) false (point false r)
    intro k hk
    obtain ⟨hk,hek⟩ := mem_filter.mp hk
    exact coord_ext ((hf k hk).1.trans (hf r hr).1.symm) (congrArg Prod.fst (hek.trans e.symm))
  calc
    _ ≤ D*(T.image holes).card := card_le_mul_card_image T _ hfib
    _ ≤ D*(2*(y^2-x^2).natAbs.divisors.card) := Nat.mul_le_mul_left _ him
    _ = _ := mul_comm ..

theorem card_opposite_le (h : Shell P S) {T : Finset Record} (hT : T ⊆ records P N S)
    (u v : Bool) {x y : ℤ} (hxy : x.natAbs ≠ y.natAbs)
    (hf : ∀ r ∈ T, root (false,u) r = x ∧ root (true,v) r = y) :
    T.card ≤ 2*(y^2-x^2).natAbs.divisors.card*(tauMax N)^2 :=
  card_opposite_of_point (pointCap_tau h) hT u v hxy hf

/-- Fixed signed roots in any two specified (distinct) slots of the actual good records. -/
def fixed (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℤ) : Finset Record :=
  (records P N S).filter fun r => root i r = x ∧ root j r = y

private lemma sq_root_le {r : Record} (h : Shell P S) (hr : r ∈ records P N S) (i : Slot) :
    (root i r)^2 ≤ ((128*N^2:ℕ):ℤ) := by
  have he := num_coord_sq i.2 (point i.1 r)
  have hn : (num (point i.1 r):ℤ) ≤ ((128*N^2:ℕ):ℤ) := by exact_mod_cast num_point_le h hr i.1
  dsimp only [root]; linarith only [he,hn,sq_nonneg (coord (!i.2) (point i.1 r))]

private lemma diff_le {r : Record} (h : Shell P S) (hr : r ∈ records P N S) (i j : Slot) :
    ((root j r)^2 - (root i r)^2).natAbs ≤ 128*N^2 := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  exact abs_sub_le_of_nonneg_of_le (sq_nonneg _) (sq_root_le h hr j) (sq_nonneg _) (sq_root_le h hr i)

private lemma card_fixed_of_point (h : Shell P S) {D : ℕ} (hD : PointCap P N S D) {i j : Slot} (hij : i ≠ j) (x y : ℤ) :
    (fixed P N S i j x y).card ≤ 2*tauMax N*D := by
  rcases i with ⟨s,u⟩; rcases j with ⟨t,v⟩
  let T := fixed P N S (s,u) (t,v) x y
  change T.card ≤ _
  have sub : T ⊆ records P N S := filter_subset ..
  have hf (r) (hr : r ∈ T) : root (s,u) r = x ∧ root (t,v) r = y := (mem_filter.mp hr).2
  rcases T.eq_empty_or_nonempty with he | ⟨r,hr⟩
  · simp [he]
  have hxy := roots_distinct_of_mem (sub hr) hij
  rw [(hf r hr).1, (hf r hr).2] at hxy
  by_cases hst : s = t
  · subst t
    have hsame (k) (hk : k ∈ T) : point s k = point s r := by
      have h₁ := (hf k hk).1.trans (hf r hr).1.symm
      have h₂ := (hf k hk).2.trans (hf r hr).2.symm
      cases u <;> cases v <;> first | exact (hij rfl).elim | exact Zsqrtd.ext h₁ h₂ | exact Zsqrtd.ext h₂ h₁
    have hcap : 0 < tauMax N := (card_pos.mpr ⟨_, (mem_product.mp (labels_mem_divisors (sub hr) s)).1⟩).trans_le
      (le_tauMax (num_point_le h (sub hr) s))
    exact (hD T sub s _ hsame).trans (Nat.le_mul_of_pos_left D (by positivity))
  · have opp {u' v' : Bool} {a c : ℤ} (hac : a.natAbs ≠ c.natAbs)
        (H : ∀ k ∈ T, root (false,u') k = a ∧ root (true,v') k = c) : T.card ≤ 2*tauMax N*D := by
      have hd := diff_le h (sub hr) (false,u') (true,v')
      rw [(H r hr).1, (H r hr).2] at hd
      apply (card_opposite_of_point hD sub _ _ hac H).trans
      gcongr; exact le_tauMax hd
    cases s <;> cases t
    · exact (hst rfl).elim
    · exact opp hxy hf
    · exact opp hxy.symm fun k hk => (hf k hk).symm
    · exact (hst rfl).elim

/-- All six choices of two slots, in either order, with arbitrary prescribed signed values. -/
theorem card_fixed_le (h : Shell P S) {i j : Slot} (hij : i ≠ j) (x y : ℤ) :
    (fixed P N S i j x y).card ≤ 2*(tauMax N)^3 :=
  (card_fixed_of_point h (pointCap_tau h) hij x y).trans_eq (by ring)

/-- A restricted entry of the actual weighted, truncated kernel. The two fixed roots
are atoms, not densities relative to the interval's uniform measure. -/
def entry (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℤ) (W : Record → ℂ) :=
  (∑ r ∈ fixed P N S i j x y, (num (beta r.1.1 r.1.2):ℂ)*W r) / ((N:ℂ)^2*(S.card:ℂ)^2)

def mass (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℤ) : ℝ :=
  (∑ r ∈ fixed P N S i j x y, (num (beta r.1.1 r.1.2):ℝ)) / ((N:ℝ)^2*(S.card:ℝ)^2)

lemma mass_nonneg (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℤ) : 0 ≤ mass P N S i j x y := by
  unfold mass; positivity

/-- Enforce the slot assignments belonging to this side, without modifying the
other coordinates or imposing a second copy of the good-record gate. -/
def gate (s : Bool) (i j : Slot) (x y : ℤ) (F : PFn) (z : G) : ℂ :=
  if (i.1 = s → coord i.2 z = x) ∧ (j.1 = s → coord j.2 z = y) then F z else 0

private lemma gate_product (r : Record) (i j : Slot) (x y : ℤ) (F H : PFn) :
    gate false i j x y F (point false r) * conj (gate true i j x y H (point true r)) =
    if root i r = x ∧ root j r = y then F (point false r) * conj (H (point true r)) else 0 := by
  rcases i with ⟨s,u⟩; rcases j with ⟨t,v⟩
  by_cases hx : coord u (point s r) = x <;> by_cases hy : coord v (point t r) = y <;>
    cases s <;> cases t <;> simp [gate, root, hx, hy]

theorem law_gated_eq_entry (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℤ) (F H : PFn) :
    law P N S true (gate false i j x y F) (gate true i j x y H) =
    entry P N S i j x y (fun r => F (point false r) * conj (H (point true r))) := by
  rw [law_true_eq_records, entry, fixed, sum_filter]
  congr 1; apply sum_congr rfl; intro r _; rw [gate_product]; split_ifs <;> simp

theorem entry_one (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℤ) :
    entry P N S i j x y (fun _ => 1) = (mass P N S i j x y : ℂ) := by simp [entry, mass]

theorem law_gated_one (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℤ) :
    law P N S true (gate false i j x y 1) (gate true i j x y 1) = (mass P N S i j x y : ℂ) := by
  rw [law_gated_eq_entry]; simpa using entry_one P N S i j x y

private lemma norm_entry_of_card (h : Shell P S) (i j : Slot) (x y : ℤ) {D : ℕ}
    (hc : (fixed P N S i j x y).card ≤ D) (W : Record → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r ∈ fixed P N S i j x y, ‖W r‖ ≤ B) :
    ‖entry P N S i j x y W‖ ≤ (16*(D:ℝ)*((P:ℝ)/S.card)^2/N^2)*B := by
  let T := fixed P N S i j x y
  have hsum : ‖∑ r ∈ T, (num (beta r.1.1 r.1.2):ℂ)*W r‖ ≤ (D:ℝ)*(16*(P:ℝ)^2*B) := calc
    _ ≤ ∑ _r ∈ T, 16*(P:ℝ)^2*B := by
      apply norm_sum_le_of_le; intro r hr
      obtain ⟨hp,ht,_⟩ := (mem_records.mp (mem_filter.mp hr).1).1
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast h.num_beta_le hp ht) (hb r hr) (norm_nonneg _) (by positivity)
    _ = (T.card:ℝ)*(16*(P:ℝ)^2*B) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  rw [entry, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ (N:ℝ)^2*(S.card:ℝ)^2)).trans_eq
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Explicit finite-scale bound with no lower bound on `#S` (including empty shells). -/
theorem norm_entry_le (h : Shell P S) {i j : Slot} (hij : i ≠ j) (x y : ℤ) (W : Record → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ r ∈ fixed P N S i j x y, ‖W r‖ ≤ B) :
    ‖entry P N S i j x y W‖ ≤ 32*(tauMax N:ℝ)^3*((P:ℝ)/S.card)^2/N^2*B := by
  apply (norm_entry_of_card h i j x y (card_fixed_le h hij x y) W hB hb).trans_eq
  push_cast; ring

theorem mass_le (h : Shell P S) {i j : Slot} (hij : i ≠ j) (x y : ℤ) :
    mass P N S i j x y ≤ 32*(tauMax N:ℝ)^3*((P:ℝ)/S.card)^2/N^2 := by
  have H := norm_entry_le (N := N) h hij x y (fun _ => 1) zero_le_one (fun _ _ => norm_one.le)
  simpa only [entry_one, Complex.norm_real, Real.norm_of_nonneg (mass_nonneg ..), mul_one] using H

/-! At `N=P^32` the same-side bound is even absolute: an integer of size
`128 N²` cannot have 96+1 distinct prime factors `≥P` when `2≤P`. This saves
two powers of the divisor maximum in the final finite bound. -/

private def largeLabels (P m : ℕ) := m.primeFactors.filter (P ≤ ·)

private lemma card_largeLabels_le (hP : 2 ≤ P) {m : ℕ} (hm : m ≤ 128*(P^32)^2) :
    (largeLabels P m).card ≤ 96 := by
  rcases eq_or_ne m 0 with rfl | hm₀
  · simp [largeLabels]
  let L := largeLabels P m
  have hm' : ∏ p ∈ L, p ∣ m := Finset.prod_primes_dvd m
    (fun _ hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.prime)
    (fun _ hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1)
  have h128 : 128 ≤ P^32 := (by decide : 128 ≤ 2^32).trans (Nat.pow_le_pow_left hP _)
  apply (Nat.pow_le_pow_iff_right hP).mp
  calc
    P^L.card = ∏ _p ∈ L, P := by simp
    _ ≤ ∏ p ∈ L, p := prod_le_prod' fun _ hp => (mem_filter.mp hp).2
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm₀) hm'
    _ ≤ 128*(P^32)^2 := hm
    _ ≤ (P^32)*(P^32)^2 := Nat.mul_le_mul_right _ h128
    _ = P^96 := by ring

/-- Stronger than the same-side divisor-square bound at the polynomial shell scale. -/
theorem card_fixed_point_pow32 (h : Shell P S) (hP : 2 ≤ P) {T : Finset Record}
    (hT : T ⊆ records P (P^32) S) (s : Bool) {z : G} (hf : ∀ r ∈ T, point s r = z) : T.card ≤ 9216 := by
  rcases T.eq_empty_or_nonempty with he | ⟨r,hr⟩
  · simp [he]
  let L := largeLabels P (num z)
  have hn := num_point_le h (hT hr) s
  rw [hf r hr] at hn
  have hc : L.card ≤ 96 := card_largeLabels_le hP hn
  apply le_trans _ (show (L ×ˢ L).card ≤ 9216 from (card_product ..).le.trans (Nat.mul_le_mul hc hc))
  apply card_le_card_of_injOn (fun r : Record => (num r.1.1,num r.1.2))
  · intro k hk
    obtain ⟨hp,ht,_⟩ := (mem_records.mp (hT hk)).1
    have hd := labels_mem_divisors (hT hk) s
    dsimp only at hd; rw [hf k hk] at hd
    obtain ⟨h₁,h₂⟩ := mem_product.mp hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.prime _ hp, Nat.mem_divisors.mp h₁⟩, h.lo _ hp⟩,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.prime _ ht, Nat.mem_divisors.mp h₂⟩, h.lo _ ht⟩⟩
  · exact fun k hk t ht hl => record_eq_of_label_point h (hT hk) (hT ht) s hl ((hf k hk).trans (hf t ht).symm)

theorem card_fixed_pow32 (h : Shell P S) (hP : 2 ≤ P) {i j : Slot} (hij : i ≠ j) (x y : ℤ) :
    (fixed P (P^32) S i j x y).card ≤ 18432*tauMax (P^32) := by
  have hD : PointCap P (P^32) S 9216 := fun _ hT s _ hf => card_fixed_point_pow32 h hP hT s hf
  exact (card_fixed_of_point h hD hij x y).trans_eq (by ring)

theorem norm_entry_pow32 (h : Shell P S) (hP : 2 ≤ P) {i j : Slot} (hij : i ≠ j) (x y : ℤ)
    (W : Record → ℂ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ r ∈ fixed P (P^32) S i j x y, ‖W r‖ ≤ B) :
    let N := P^32
    ‖entry P N S i j x y W‖ ≤ 294912*(tauMax N:ℝ)*((P:ℝ)/S.card)^2/(N:ℝ)^2*B := by
  dsimp only
  apply (norm_entry_of_card h i j x y (card_fixed_pow32 h hP hij x y) W hB hb).trans_eq
  push_cast; ring

theorem mass_pow32 (h : Shell P S) (hP : 2 ≤ P) {i j : Slot} (hij : i ≠ j) (x y : ℤ) :
    let N := P^32
    mass P N S i j x y ≤ 294912*(tauMax N:ℝ)*((P:ℝ)/S.card)^2/(N:ℝ)^2 := by
  have H := norm_entry_pow32 h hP hij x y (fun _ => 1) zero_le_one (fun _ _ => norm_one.le)
  simpa only [entry_one, Complex.norm_real, Real.norm_of_nonneg (mass_nonneg ..), mul_one] using H

/-- An individual retained atom already costs at least `(P/#S)²/N²`. Thus the
shell-density factor in the mass estimate is not just a loss in the proof. -/
theorem atom_le_mass (h : Shell P S) {r : Record} (hr : r ∈ records P N S) (i j : Slot) :
    ((P:ℝ)/S.card)^2/N^2 ≤ mass P N S i j (root i r) (root j r) := by
  let T := fixed P N S i j (root i r) (root j r)
  have ht : r ∈ T := mem_filter.mpr ⟨hr,rfl,rfl⟩
  obtain ⟨hp,hq,_⟩ := (mem_records.mp hr).1
  have hq' : (P:ℝ)^2 ≤ num (beta r.1.1 r.1.2) := by
    rw [sq, num_beta]; exact_mod_cast Nat.mul_le_mul (h.lo _ hp) (h.lo _ hq)
  have hs : (P:ℝ)^2 ≤ ∑ k ∈ T, (num (beta k.1.1 k.1.2):ℝ) := hq'.trans
    (single_le_sum (f := fun k : Record => (num (beta k.1.1 k.1.2):ℝ)) (fun _ _ => Nat.cast_nonneg _) ht)
  unfold mass
  apply le_trans _ (div_le_div_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (N:ℝ)^2*(S.card:ℝ)^2))
  apply le_of_eq; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-! ## The divisor estimate and subpower scaling

We include the short elementary `CollDel.divisor_card_pow_le` proof locally:
this keeps the file importable against `P773Kernel` alone (in particular it does
not require a collision-deletion or prime-shell module in the build). -/
private theorem divisor_card_pow_le {j : ℕ} (hj : 0 < j) :
    ∃ C : ℕ, ∀ n : ℕ, n.divisors.card^j ≤ C*n := by
  let B : ℕ := 2^j
  let c : ℕ := j^j
  let cost (p : ℕ) := if p < B then c else 1
  have small (e : ℕ) : (e+1)^j ≤ c * 2^e := by
    have hrem := Nat.mod_lt e hj
    have hdiv := Nat.div_add_mod e j
    have hm : e+1 ≤ j*(e/j+1) := by rw [Nat.mul_add_one]; omega
    calc
      _ ≤ (j * 2^(e/j))^j := Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left j Nat.lt_two_pow_self)) _
      _ = c * 2^((e/j)*j) := by rw [mul_pow, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left c (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self ..))
  have big (e p : ℕ) (hp : B ≤ p) : (e+1)^j ≤ p^e := calc
    _ ≤ (2^e)^j := Nat.pow_le_pow_left Nat.lt_two_pow_self j
    _ = B^e := by dsimp [B]; rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hp e
  refine ⟨c^B, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow hj.ne']
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p+1)^j ≤ cost p * p^n.factorization p := by
    by_cases h : p < B
    · rw [show cost p = c by simp [cost,h]]
      exact (small _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
    · simpa [cost,h] using big (n.factorization p) p (not_lt.mp h)
  have hcount : (n.primeFactors.filter (· < B)).card ≤ B := by
    simpa using card_le_card (show n.primeFactors.filter (· < B) ⊆ range B from
      fun _ h ↦ mem_range.mpr (mem_filter.mp h).2)
  have hc : ∏ p ∈ n.primeFactors, cost p ≤ c^B := by
    simp only [cost, ← prod_filter, prod_const]
    exact pow_le_pow_right₀ (Nat.one_le_pow j j hj) hcount
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p+1)^j := by rw [Nat.card_divisors hn, prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (cost p * p^n.factorization p) := prod_le_prod' hfac
    _ = (∏ p ∈ n.primeFactors, cost p) * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right n hc

/-- Uniform subpower bound for the actual finite maximum, including any fixed
constant. The threshold is independent of all labels and of both fixed roots. -/
theorem eventually_mul_tauMax_le (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((A*tauMax N:ℕ):ℝ) ≤ (N:ℝ)^ε := by
  obtain ⟨j,hj⟩ := exists_nat_gt (3/ε)
  have hj₀ : 0 < j := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 3/ε).trans hj)
  obtain ⟨C,hC⟩ := divisor_card_pow_le hj₀
  filter_upwards [eventually_ge_atTop (A^j*C*128), eventually_ge_atTop 1] with N hCN hN
  obtain ⟨m,hm,hmax⟩ := (range (128*N^2+1)).exists_mem_eq_sup ⟨0, by simp⟩ (fun n => n.divisors.card)
  have hm' := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hh : (A*tauMax N)^j ≤ N^3 := calc
    _ = A^j*m.divisors.card^j := by rw [mul_pow, tauMax, hmax]
    _ ≤ A^j*(C*(128*N^2)) := Nat.mul_le_mul_left _ ((hC m).trans (Nat.mul_le_mul_left _ hm'))
    _ = (A^j*C*128)*N^2 := by ac_rfl
    _ ≤ N*N^2 := Nat.mul_le_mul_right _ hCN
    _ = _ := by ring
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hj₀.ne').mp
  calc
    _ ≤ (N:ℝ)^3 := by exact_mod_cast hh
    _ = (N:ℝ)^(3:ℝ) := (Real.rpow_natCast _ 3).symm
    _ ≤ (N:ℝ)^(ε*j) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith [(div_lt_iff₀ hε).mp hj])
    _ = _ := Real.rpow_mul_natCast (Nat.cast_nonneg N) ε j

private lemma pow32_tendsto : Tendsto (fun P : ℕ => P^32) atTop atTop :=
  tendsto_atTop_mono' atTop (Eventually.of_forall fun _ => Nat.le_pow (by decide)) tendsto_id

/-- Subpower cap times the necessary density factor, uniform in all shells,
slot assignments and bounded tests. This uses the divisor theorem, not a
divisor-bound hypothesis supplied by the caller. -/
theorem eventually_entry_pow32_ratio {ε : ℝ} (hε : 0 < ε) : ∀ᶠ P : ℕ in atTop,
    let N := P^32
    ∀ (S : Finset G), Shell P S → ∀ (i j : Slot), i ≠ j → ∀ (x y : ℤ) (W : Record → ℂ) (B : ℝ),
    0 ≤ B → (∀ r ∈ fixed P N S i j x y, ‖W r‖ ≤ B) →
    ‖entry P N S i j x y W‖ ≤ (N:ℝ)^ε*((P:ℝ)/S.card)^2/(N:ℝ)^2*B := by
  filter_upwards [pow32_tendsto.eventually (eventually_mul_tauMax_le 294912 hε), eventually_ge_atTop 2]
    with P hτ hP
  dsimp only; intro S h i j hij x y W B hB hb
  apply (norm_entry_pow32 h hP hij x y W hB hb).trans
  gcongr; exact_mod_cast hτ

theorem eventually_mass_pow32_ratio {ε : ℝ} (hε : 0 < ε) : ∀ᶠ P : ℕ in atTop,
    let N := P^32
    ∀ (S : Finset G), Shell P S → ∀ (i j : Slot), i ≠ j → ∀ x y,
    mass P N S i j x y ≤ (N:ℝ)^ε*((P:ℝ)/S.card)^2/(N:ℝ)^2 := by
  filter_upwards [eventually_entry_pow32_ratio hε] with P hP
  dsimp only; intro S h i j hij x y
  simpa only [entry_one, Complex.norm_real, Real.norm_of_nonneg (mass_nonneg ..), mul_one] using
    hP S h i j hij x y (fun _ => 1) 1 zero_le_one (fun _ _ => norm_one.le)

/-- On rich shells `#S ≥ P^(1-δ)` for arbitrarily small `δ`, the mass of
*any two* prescribed slots is `N^o(1)/N²`. The displayed finite density test
is sufficient for the given `ε`, not asserted for arbitrary thin sub-shells. -/
theorem eventually_mass_pow32_rich {ε : ℝ} (hε : 0 < ε) : ∀ᶠ P : ℕ in atTop,
    let N := P^32
    ∀ (S : Finset G), Shell P S → (P:ℝ)^(1-8*ε) ≤ S.card → ∀ (i j : Slot), i ≠ j → ∀ x y,
    mass P N S i j x y ≤ (N:ℝ)^ε/(N:ℝ)^2 := by
  filter_upwards [eventually_mass_pow32_ratio (half_pos hε), eventually_ge_atTop 1] with P H hP
  dsimp only; intro S h hm i j hij x y
  let N := P^32
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have hn : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hr : (P:ℝ)/S.card ≤ (N:ℝ)^(ε/4) := calc
    _ ≤ (P:ℝ)/(P:ℝ)^(1-8*ε) := div_le_div_of_nonneg_left hp.le (Real.rpow_pos_of_pos hp _) hm
    _ = (P:ℝ)^(1:ℝ)/(P:ℝ)^(1-8*ε) := by rw [Real.rpow_one]
    _ = (P:ℝ)^(8*ε) := by rw [← Real.rpow_sub hp, sub_sub_cancel]
    _ = _ := by
      dsimp [N]; push_cast
      rw [← Real.rpow_natCast_mul hp.le]; congr 1; push_cast; ring
  apply (H S h i j hij x y).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    (N:ℝ)^(ε/2)*((P:ℝ)/S.card)^2 ≤ (N:ℝ)^(ε/2)*((N:ℝ)^(ε/4))^2 := by gcongr
    _ = _ := by rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]; congr 1; push_cast; ring

/-- Positivity of the counting weights gives domination for arbitrary complex
frozen tests. No cancellation, sign condition, or support assumption on the
other two slots is required. -/
theorem norm_entry_le_mass (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℤ) (W : Record → ℂ) {B : ℝ}
    (hb : ∀ r ∈ fixed P N S i j x y, ‖W r‖ ≤ B) : ‖entry P N S i j x y W‖ ≤ mass P N S i j x y * B := by
  let T := fixed P N S i j x y
  have hs : ‖∑ r ∈ T, (num (beta r.1.1 r.1.2):ℂ)*W r‖ ≤ (∑ r ∈ T, (num (beta r.1.1 r.1.2):ℝ))*B := by
    rw [sum_mul]
    apply norm_sum_le_of_le; intro r hr; rw [norm_mul, Complex.norm_natCast]; gcongr; exact hb _ hr
  rw [entry, mass, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (N:ℝ)^2*(S.card:ℝ)^2)).trans_eq (by ring)

/-- Direct bounded-slot estimate on `P773Kernel.law true` with any two signed
coordinates prescribed. Taking both functions identically 1 recovers the mass. -/
theorem eventually_law_gated_pow32 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ P : ℕ in atTop,
    let N := P^32
    ∀ (S : Finset G), Shell P S → (P:ℝ)^(1-8*ε) ≤ S.card → ∀ (i j : Slot), i ≠ j → ∀ x y (F H : PFn) (B : ℝ),
    (∀ z w, ‖F z‖*‖H w‖ ≤ B) → ‖law P N S true (gate false i j x y F) (gate true i j x y H)‖ ≤
      (N:ℝ)^ε/(N:ℝ)^2*B := by
  filter_upwards [eventually_mass_pow32_rich hε] with P hP
  dsimp only; intro S h hm i j hij x y F H B hb
  rw [law_gated_eq_entry]
  apply (norm_entry_le_mass _ _ _ _ _ _ _ _ fun r _ => ?_).trans
  · exact mul_le_mul_of_nonneg_right (hP S h hm i j hij x y) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb 0 0))
  · simpa only [norm_mul, Complex.norm_conj] using hb (point false r) (point true r)

/-- Absolute-root atoms, as used when passing from signed roots to squares. -/
def absMass (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℕ) : ℝ :=
  (∑ r ∈ records P N S with (root i r).natAbs = x ∧ (root j r).natAbs = y,
    (num (beta r.1.1 r.1.2):ℝ))/((N:ℝ)^2*(S.card:ℝ)^2)

theorem absMass_eq_sum_mass (P N : ℕ) (S : Finset G) (i j : Slot) (x y : ℕ) :
    absMass P N S i j x y = ∑ t ∈ ({(x:ℤ),-(x:ℤ)} : Finset ℤ) ×ˢ {(y:ℤ),-(y:ℤ)},
      mass P N S i j t.1 t.2 := by
  unfold absMass mass; rw [← sum_div]; congr 1
  symm
  simpa only [fixed, Prod.ext_iff, mem_product, mem_insert, mem_singleton, Int.natAbs_eq_iff] using
    sum_fiberwise_eq_sum_filter (records P N S) (({(x:ℤ),-(x:ℤ)} : Finset ℤ) ×ˢ {(y:ℤ),-(y:ℤ)})
      (fun r => (root i r,root j r)) (fun r => (num (beta r.1.1 r.1.2):ℝ))

theorem absMass_le_four {i j : Slot} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ x y, mass P N S i j x y ≤ D) (x y : ℕ) : absMass P N S i j x y ≤ 4*D := by
  rw [absMass_eq_sum_mass]
  apply (sum_le_card_nsmul _ _ D fun t _ => hf t.1 t.2).trans
  simp only [nsmul_eq_mul, card_product]
  have hc := Nat.mul_le_mul (card_le_two (a := (x:ℤ)) (b := -(x:ℤ))) (card_le_two (a := (y:ℤ)) (b := -(y:ℤ)))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD

theorem eventually_absMass_pow32_rich {ε : ℝ} (hε : 0 < ε) : ∀ᶠ P : ℕ in atTop,
    let N := P^32
    ∀ (S : Finset G), Shell P S → (P:ℝ)^(1-8*ε) ≤ S.card → ∀ (i j : Slot), i ≠ j → ∀ x y,
    absMass P N S i j x y ≤ 4*((N:ℝ)^ε/(N:ℝ)^2) := by
  filter_upwards [eventually_mass_pow32_rich hε] with P hP
  dsimp only; intro S h hm i j hij x y
  exact absMass_le_four (by positivity) (hP S h hm i j hij) x y

private lemma card_grid_lower (n : ℕ) : n*n ≤ (P773PivotGrid.box (n:ℝ)).card := by
  have hs : ((range n) ×ˢ (range n)).card ≤ (P773PivotGrid.box (n:ℝ)).card := by
    apply card_le_card_of_injOn (fun t : ℕ × ℕ => (⟨(t.1:ℤ),(t.2:ℤ)⟩ : G))
    · intro t ht
      obtain ⟨hx,hy⟩ := mem_product.mp (show t ∈ range n ×ˢ range n from ht)
      apply P773PivotGrid.mem_box.mpr
      change |(((t.1:ℤ):ℝ))| ≤ (n:ℝ) ∧ |(((t.2:ℤ):ℝ))| ≤ (n:ℝ)
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg t.1 : (0:ℝ) ≤ t.1),
        abs_of_nonneg (Nat.cast_nonneg t.2 : (0:ℝ) ≤ t.2), Nat.cast_le]
      exact ⟨(mem_range.mp hx).le,(mem_range.mp hy).le⟩
    · intro u _ v _ he
      apply Prod.ext
      · exact_mod_cast (show (u.1:ℤ) = v.1 from congrArg Zsqrtd.re he)
      · exact_mod_cast (show (u.2:ℤ) = v.2 from congrArg Zsqrtd.im he)
  simpa only [card_product, card_range] using hs

/-- Regular labels really have retained parameters, even in the fixed box of
radius 100. This checks the lower bound `atom_le_mass` is not vacuous. -/
theorem exists_small_good {b : G} (hb : Regular b) :
    ∃ a ∈ P773PivotGrid.box 100, fourGood (a*b) (a*star b) := by
  classical
  have hs := card_grid_lower 100
  by_contra! he
  have ha : alphaBox 1 50 = P773PivotGrid.box 100 := by norm_num [alphaBox]
  have e : badAlpha 1 50 b = alphaBox 1 50 := filter_true_of_mem (fun a h => he a (ha ▸ h))
  have hc := card_badAlpha_le 1 50 hb
  rw [e,ha] at hc
  norm_num at hc
  have hs' : (10000:ℝ) ≤ (P773PivotGrid.box 100).card := by exact_mod_cast hs
  linarith

/-- Any shell with even two labels carries a two-slot atom of at least this
mass, for *each* choice of the slots. In particular the factor `(P/#S)²`
cannot simply be dropped for arbitrary subcollections of prime representatives. -/
theorem exists_mass_ge_pow32 (h : Shell P S) (hP : 2 ≤ P) (hS : 1 < S.card) (i j : Slot) :
    ∃ x y, ((P:ℝ)/S.card)^2/((P^32:ℕ):ℝ)^2 ≤ mass P (P^32) S i j x y := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hS
  obtain ⟨a,ha,hg⟩ := exists_small_good (beta_geometry h hp hq hne).2.2
  have hb : (100:ℝ) ≤ 2*((P^32:ℕ):ℝ)/P := by
    have H : 100 ≤ 2*P^31 := (by decide : 100 ≤ 2*2^31).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _))
    have e : 2*((P^32:ℕ):ℝ)/P = 2*(P:ℝ)^31 := by
      have h₀ : (P:ℝ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
      push_cast; rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ h₀]
    rw [e]; exact_mod_cast H
  let r : Record := ((p,q),a)
  have hr : r ∈ records P (P^32) S := by
    apply mem_records.mpr
    exact ⟨⟨hp,hq,hne⟩, P773PivotGrid.mem_box.mpr ⟨(P773PivotGrid.mem_box.mp ha).1.trans hb,
      (P773PivotGrid.mem_box.mp ha).2.trans hb⟩, hg⟩
  exact ⟨_,_,atom_le_mass h hr i j⟩

end
end P773KernelBounds
