import FormalConjecturesUtil

/-! # Integer midpoint Gram for the short alias comb

The parity bijection and the positive two-frequency Gram envelope used in the
alias-exhaustion argument. These results do not assert a formalization of the
full inverse or of Erdős 773. -/
namespace MidpointCombGram773
open scoped BigOperators ComplexConjugate
open Finset

/-- No division in the phase after splitting by parity. -/
def midEquiv : ℤ × ℤ ≃ Fin 2 × ℤ × ℤ where
  toFun hk := (⟨((hk.1+hk.2)%2).toNat, by omega⟩, (hk.1+hk.2)/2, (hk.1-hk.2)/2)
  invFun t := (t.2.1+t.2.2+(t.1.val:ℤ),t.2.1-t.2.2)
  left_inv := by rintro ⟨h,k⟩; dsimp; ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨p,hp⟩,n,m⟩
    dsimp
    ext <;> dsimp <;> omega

/-- Midpoint vectors before taking the autocorrelation and its absolute square. -/
noncomputable def mid (f : ℤ → ℂ) (p n s : ℤ) : ℂ := f (s+n+p)*f (s-n)

/-- Genuine parallelogram entry, with no assuming a synthetic shift row. -/
noncomputable def rect (f : ℤ → ℂ) (h k x : ℤ) : ℂ :=
  f (x+h+k)*f x * conj (f (x+h)*f (x+k))

theorem midpoint_entry (f : ℤ → ℂ) (p n m s : ℤ) :
    rect f (n+m+p) (n-m) (s-n) = mid f p n s * conj (mid f p m s) := by
  unfold rect mid
  rw [show s-n+(n+m+p)+(n-m) = s+n+p by ring,
    show s-n+(n+m+p) = s+m+p by ring, show s-n+(n-m) = s-m by ring]

theorem midpoint_phase (p n m l ζ : ℝ) :
    l*(n+m+p)+ζ*(n-m) = p*l + (l+ζ)*n-(ζ-l)*m := by ring

variable {ι κ : Type*}
/-- Counting scalar product, linear in the first argument. -/
noncomputable def pair (S : Finset κ) (f g : κ → ℂ) : ℂ := ∑ x ∈ S, f x*conj (g x)
/-- Entry of the positive rank-one kernel associated with `f`. -/
noncomputable def lift (f : κ → ℂ) (z : κ × κ) : ℂ := f z.1*conj (f z.2)

/-- The absolute-square Gram is itself a Gram in pairs of coordinates. -/
theorem lift_pair (S : Finset κ) (f g : κ → ℂ) :
    pair (S ×ˢ S) (lift f) (lift g) = (Complex.normSq (pair S f g) : ℂ) := by
  classical
  rw [← Complex.mul_conj]
  simp only [pair, sum_product, lift, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

noncomputable def mix (J : Finset ι) (a : ι → ℂ) (g : ι → κ → ℂ) (x : κ) : ℂ :=
  ∑ n ∈ J, a n * g n x

/-- Sesquilinear expansion without any ambient Hilbert space API. -/
theorem mix_pair (S : Finset κ) (J : Finset ι) (a b : ι → ℂ) (g : ι → κ → ℂ) :
    pair S (mix J a g) (mix J b g) =
      ∑ n ∈ J, ∑ m ∈ J, (a n*conj (b m)) * pair S (g n) (g m) := by
  classical
  unfold pair mix
  conv_rhs => rw [sum_comm]
  simp only [map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm (s:=S) (t:=J)]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s:=S) (t:=J)]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro x _
  ring

/-- Actual positive two-frequency Gram. Weights may be arbitrary complex
numbers. In the application they are the characters at `λ+ζ` and `ζ-λ`. -/
theorem midpoint_fourier_gram (S : Finset κ) (J : Finset ι)
    (a b : ι → ℂ) (g : ι → κ → ℂ) :
    (∑ n ∈ J, ∑ m ∈ J, (a n*conj (b m)) * (Complex.normSq (pair S (g n) (g m)) : ℂ)) =
    pair (S ×ˢ S) (mix J a (fun n => lift (g n))) (mix J b (fun n => lift (g n))) := by
  simp only [mix_pair, lift_pair]

noncomputable def energy (S : Finset κ) (f : κ → ℂ) : ℝ := ∑ x ∈ S, ‖f x‖^2

theorem two_pair_le (S : Finset κ) (f g : κ → ℂ) :
    2*‖pair S f g‖ ≤ energy S f + energy S g := by
  unfold pair energy
  calc
    2 * ‖∑ x ∈ S, f x * conj (g x)‖ ≤ 2 * ∑ x ∈ S, ‖f x * conj (g x)‖ := by
      gcongr; apply norm_sum_le
    _ ≤ _ := by
      rw [mul_sum, ←sum_add_distrib]
      apply sum_le_sum
      intro x _
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖f x‖-‖g x‖)]

/-- Norm of the two-frequency kernel controlled by the diagonal frequency
envelopes; no sign assertion on the transform of a positive spatial array. -/
theorem midpoint_fourier_le (S : Finset κ) (J : Finset ι)
    (a b : ι → ℂ) (g : ι → κ → ℂ) :
    2*‖∑ n ∈ J, ∑ m ∈ J, (a n*conj (b m)) * (Complex.normSq (pair S (g n) (g m)) : ℂ)‖ ≤
      energy (S ×ˢ S) (mix J a (fun n => lift (g n))) +
      energy (S ×ˢ S) (mix J b (fun n => lift (g n))) := by
  rw [midpoint_fourier_gram]
  exact two_pair_le _ _ _

theorem energy_nonneg (S : Finset κ) (f : κ → ℂ) : 0 ≤ energy S f := by
  unfold energy
  positivity

theorem pair_self (S : Finset κ) (f : κ → ℂ) : pair S f f = (energy S f : ℂ) := by
  simp only [pair, energy, Complex.mul_conj, Complex.ofReal_sum, Complex.normSq_eq_norm_sq]

theorem pair_conj (S : Finset κ) (f g : κ → ℂ) : conj (pair S f g) = pair S g f := by
  unfold pair
  simp only [map_sum, map_mul, Complex.conj_conj]
  apply sum_congr rfl
  intros
  ring

theorem pair_norm_comm (S : Finset κ) (f g : κ → ℂ) : ‖pair S f g‖ = ‖pair S g f‖ := by
  rw [←pair_conj, Complex.norm_conj]

theorem pair_sq_le (S : Finset κ) (f g : κ → ℂ) :
    ‖pair S f g‖^2 ≤ energy S f*energy S g := by
  unfold pair energy
  calc
    _ ≤ (∑ x ∈ S, ‖f x * conj (g x)‖)^2 := by
      gcongr; apply norm_sum_le
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_conj]
      exact sum_mul_sq_le_sq_mul_sq S _ _

/-- Finite row-sum estimate for synthesis. This alternative to a large-sieve
API suffices at `N=P^32`: Gram entries for distinct bounded-denominator
frequencies are small individually by the ordinary geometric sum. -/
theorem synth_le (S : Finset κ) (J : Finset ι) (g : ι → κ → ℂ) (a : ι → ℂ) (L : ℝ)
    (hL : ∀ i ∈ J, (∑ j ∈ J, ‖pair S (g i) (g j)‖) ≤ L) :
    energy S (mix J a g) ≤ L * energy J a := by
  classical
  have h0 : energy S (mix J a g) = ‖pair S (mix J a g) (mix J a g)‖ := by
    rw [pair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg ..)]
  have h1 : energy S (mix J a g) ≤ ∑ i ∈ J, ∑ j ∈ J, ‖a i‖*‖a j‖*‖pair S (g i) (g j)‖ := by
    rw [h0, mix_pair]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, Complex.norm_conj]
    exact le_rfl
  let D (i j : ι) : ℝ := ‖pair S (g i) (g j)‖
  have hs (i j : ι) : D i j = D j i := pair_norm_comm ..
  have h2 : (∑ i ∈ J, ∑ j ∈ J, ‖a i‖^2*D i j) ≤ L * energy J a := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (hL i hi) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have h3 : (∑ i ∈ J, ∑ j ∈ J, ‖a j‖^2*D i j) ≤ L * energy J a := by
    rw [sum_comm]
    convert h2 using 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs]
  have h4 : 2*(∑ i ∈ J, ∑ j ∈ J, ‖a i‖*‖a j‖*D i j) ≤
      (∑ i ∈ J, ∑ j ∈ J, ‖a i‖^2*D i j) + (∑ i ∈ J, ∑ j ∈ J, ‖a j‖^2*D i j) := by
    simp only [mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have ht : 0 ≤ (‖a i‖-‖a j‖)^2*D i j := mul_nonneg (sq_nonneg _) (norm_nonneg _)
    nlinarith
  change energy S (mix J a g) ≤ ∑ i ∈ J, ∑ j ∈ J, ‖a i‖*‖a j‖*D i j at h1
  linarith

/-- Dual finite Bessel estimate with no separation theorem as an assumption,
just the actual row sums of the finite character Gram. -/
theorem finite_bessel (S : Finset κ) (J : Finset ι) (g : ι → κ → ℂ) (f : κ → ℂ) (L : ℝ)
    (hL : ∀ i ∈ J, (∑ j ∈ J, ‖pair S (g i) (g j)‖) ≤ L) (hpos : 0 ≤ L) :
    energy J (fun i => pair S f (g i)) ≤ L * energy S f := by
  classical
  let a (i : ι) := pair S f (g i)
  let y := mix J a g
  have h0 : pair S f y = (energy J a : ℂ) := by
    change pair S f (mix J a g) = _
    unfold pair mix
    simp only [map_sum, map_mul, mul_sum]
    rw [sum_comm]
    have hw : (energy J a : ℂ) = ∑ i ∈ J, a i*conj (a i) := (pair_self J a).symm
    rw [hw]
    apply sum_congr rfl
    intro i _
    rw [show a i = (∑ x ∈ S, f x * conj (g i x)) from rfl, sum_mul]
    -- only expand the un-conjugated copy of a; restore it under the conjugation
    apply sum_congr rfl
    intro x _
    change f x * (conj (a i) * conj (g i x)) = f x * conj (g i x) * conj (a i)
    ring
  have h1 := pair_sq_le S f y
  rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg ..)] at h1
  have h2 := synth_le S J g a L hL
  have h3 : energy J a ^ 2 ≤ energy S f*(L*energy J a) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (energy_nonneg ..))
  change energy J a ≤ L*energy S f
  rcases (energy_nonneg J a).eq_or_lt with he|he
  · rw [←he]; exact mul_nonneg hpos (energy_nonneg ..)
  · apply (mul_le_mul_iff_left₀ he).mp
    nlinarith


/-- Integer support box. -/
def box (N : ℕ) : Finset ℤ := Icc (-(N:ℤ)) (N:ℤ)

/-- Unnormalized genuine parallelogram coefficient. -/
noncomputable def hess (N : ℕ) (f : ℤ → ℂ) (h k : ℤ) := ∑ x ∈ box N, rect f h k x

theorem hess_midpoint (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x, x ∉ box N → f x = 0)
    (p n m : ℤ) (hn : n ∈ box N) :
    hess N f (n+m+p) (n-m) = pair (box (2*N)) (mid f p n) (mid f p m) := by
  classical
  let T := Icc (-(N:ℤ)+n) ((N:ℤ)+n)
  have hnt := mem_Icc.mp hn
  have sub : T ⊆ box (2*N) := by
    intro s hs
    have hh := mem_Icc.mp hs
    apply mem_Icc.mpr
    try dsimp [T] at hh
    norm_num at hnt ⊢
    omega
  unfold hess pair
  calc
    _ = ∑ s ∈ T, mid f p n s * conj (mid f p m s) := by
      apply sum_bij' (fun x _ => x+n) (fun s _ => s-n)
      · intro x hx
        have hx' := mem_Icc.mp hx
        apply mem_Icc.mpr; omega
      · intro s hs
        have hs' := mem_Icc.mp hs
        apply mem_Icc.mpr; omega
      · intros; omega
      · intros; omega
      · intro x hx
        simpa using midpoint_entry f p n m (x+n)
    _ = _ := by
      apply sum_subset sub
      intro s hs hsn
      have he : s-n ∉ box N := by
        intro h
        have hm := mem_Icc.mp h
        apply hsn
        apply mem_Icc.mpr; omega
      simp [mid,hf _ he]

/-- Any nonzero genuine parallelogram has all four difference coordinates
in the doubled support. -/
theorem hess_support (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x, x ∉ box N → f x = 0)
    (h k : ℤ) (hk : hess N f h k ≠ 0) :
    h ∈ box (2*N) ∧ k ∈ box (2*N) ∧ h+k ∈ box (2*N) ∧ h-k ∈ box (2*N) := by
  classical
  have ex : ∃ x ∈ box N, rect f h k x ≠ 0 := by
    by_contra! H
    exact hk (sum_eq_zero H)
  obtain ⟨x,hx,hr⟩ := ex
  have ha : x+h ∈ box N := by
    by_contra hn
    exact hr (by simp [rect, hf _ hn])
  have hb : x+k ∈ box N := by
    by_contra hn
    exact hr (by simp [rect, hf _ hn])
  have hc : x+h+k ∈ box N := by
    by_contra hn
    exact hr (by simp [rect, hf _ hn])
  simp only [box, mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at hx ha hb hc ⊢
  omega

/-- Real circle character; no prime field is chosen for the identity. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp ((2*Real.pi*t : ℝ) * Complex.I)

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e; rw [←Complex.exp_add]; congr 1; push_cast; ring

theorem conj_e (x : ℝ) : conj (e x) = e (-x) := by
  unfold e; rw [←Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem char_midpoint (p n m : ℤ) (l z : ℝ) :
    e (l*((n+m+p:ℤ):ℝ) + z*((n-m:ℤ):ℝ)) =
      e ((p:ℝ)*l) * (e ((l+z)*(n:ℝ)) * conj (e ((z-l)*(m:ℝ)))) := by
  rw [conj_e, ←e_add, ←e_add]; congr 1; push_cast; ring

/-- An actual parity chunk of the double transform of the integer Hessian,
with the original crop in `x`, exact phases, and finite windows in `n,m`.
All omitted normalizing factors are scalar powers of the root radius. -/
theorem actual_midpoint_gram (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x, x ∉ box N → f x = 0)
    (p : ℤ) (l z : ℝ) :
    (∑ n ∈ box N, ∑ m ∈ box N, e (l*((n+m+p:ℤ):ℝ) + z*((n-m:ℤ):ℝ)) *
      (Complex.normSq (hess N f (n+m+p) (n-m)) : ℂ)) =
      e ((p:ℝ)*l) * pair (box (2*N) ×ˢ box (2*N))
        (mix (box N) (fun n => e ((l+z)*(n:ℝ))) (fun n => lift (mid f p n)))
        (mix (box N) (fun n => e ((z-l)*(n:ℝ))) (fun n => lift (mid f p n))) := by
  rw [←midpoint_fourier_gram (box (2*N)) (box N) _ _ (fun n => mid f p n)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m _
  rw [hess_midpoint _ _ hf _ _ _ hn, char_midpoint]
  ring


/-- Reindex two finite crops using only containment of the actual support. -/
theorem recrop {α β M : Type*} [AddCommMonoid M] (U : Finset α) (V : Finset β)
    (E : α ≃ β) (F : α → M) (h : ∀ x, F x ≠ 0 → x ∈ U ∧ E x ∈ V) :
    (∑ x ∈ U, F x) = ∑ y ∈ V, F (E.symm y) := by
  classical
  let T := V.map E.symm.toEmbedding
  have h1 : ∀ x, F x ≠ 0 → x ∈ T := by
    intro x hx
    exact mem_map.mpr ⟨E x,(h x hx).2,by simp⟩
  calc
    _ = ∑ x ∈ U∪T, F x := by
      apply sum_subset subset_union_left
      intro x _ hx
      by_contra hn
      exact hx (h x hn).1
    _ = ∑ x ∈ T, F x := by
      symm
      apply sum_subset subset_union_right
      intro x _ hx
      by_contra hn
      exact hx (h1 x hn)
    _ = _ := by simp [T]

noncomputable def hTransform (N : ℕ) (f : ℤ → ℂ) (l z : ℝ) : ℂ :=
  ∑ a ∈ box (2*N) ×ˢ box (2*N), e (l*(a.1:ℝ)+z*(a.2:ℝ)) * (Complex.normSq (hess N f a.1 a.2) : ℂ)

/-- Whole finite double transform, with the original crops on `x,h,k`. -/
theorem actual_transform_gram (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x, x ∉ box N → f x = 0) (l z : ℝ) :
    hTransform N f l z = ∑ p : Fin 2, e ((p.val:ℝ)*l) * pair (box (2*N) ×ˢ box (2*N))
      (mix (box N) (fun n => e ((l+z)*(n:ℝ))) (fun n => lift (mid f (p.val:ℤ) n)))
      (mix (box N) (fun n => e ((z-l)*(n:ℝ))) (fun n => lift (mid f (p.val:ℤ) n))) := by
  classical
  let V := (univ : Finset (Fin 2)) ×ˢ (box N ×ˢ box N)
  unfold hTransform
  rw [recrop _ V midEquiv]
  · simp only [V, sum_product]
    apply sum_congr rfl
    intro p _
    exact_mod_cast actual_midpoint_gram N f hf (p.val:ℤ) l z
  · rintro ⟨h,k⟩ hpos
    have hhk : hess N f h k ≠ 0 := by
      intro he
      simp [he] at hpos
    obtain ⟨hh,hk,hu,hw⟩ := hess_support _ _ hf _ _ hhk
    refine ⟨mem_product.mpr ⟨hh,hk⟩,mem_product.mpr ⟨mem_univ _,?_⟩⟩
    change ((h+k)/2,(h-k)/2) ∈ box N ×ˢ box N
    simp only [mem_product, box, mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at hu hw ⊢
    omega

/-- Unnormalized ordinary ambiguity coefficient, at an arbitrary real ordinate. -/
noncomputable def amb (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (t : ℝ) :=
  ∑ x ∈ box N, f (x+h)*conj (f x)*e (-t*(x:ℝ))

/-- The horizontal coefficient array for the *actual* nonnegative ambiguity
polynomial, including all crop shifts. -/
theorem amb_power (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x, x ∉ box N → f x = 0) (h : ℤ) (t : ℝ) :
    (Complex.normSq (amb N f h t) : ℂ) =
      ∑ k ∈ box (2*N), hess N f h k * e (-t*(k:ℝ)) := by
  classical
  rw [←Complex.mul_conj]
  simp only [amb, map_sum, map_mul, Complex.conj_conj, conj_e, sum_mul, mul_sum, hess]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  let D (y : ℤ) := f (y+h)*conj (f y)*e (-t*(y:ℝ)) *
    (conj (f (x+h))*f x*e (-(-t*(x:ℝ))))
  have rr := recrop (box N) (box (2*N)) (Equiv.addLeft (-x)) D (by
    intro y hy
    have hy' : y ∈ box N := by
      by_contra hny
      simp [D,hf _ hny] at hy
    refine ⟨hy',?_⟩
    change -x+y ∈ box (2*N)
    simp only [box, mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at hx hy' ⊢
    omega)
  change (∑ y ∈ box N, D y) = _
  rw [rr]
  apply sum_congr rfl
  intro k _
  rw [show (Equiv.addLeft (-x)).symm k = x + k by change - -x + k = _; abel]
  dsimp only [D]; unfold rect
  rw [show x+k+h = x+h+k by ring, map_mul]
  have hc : e (-t*((x+k:ℤ):ℝ))*e (-(-t*(x:ℝ))) = e (-t*(k:ℝ)) := by
    rw [←e_add]; congr 1; push_cast; ring
  linear_combination (f (x+h+k)*f x*conj (f (x+h))*conj (f (x+k))) * hc


theorem e_zero : e 0 = 1 := by simp [e]

theorem e_int (n : ℤ) : e (n:ℝ) = 1 := by
  rw [e, show (((2 * Real.pi * (n:ℝ) : ℝ):ℂ)*Complex.I) =
      (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem e_one_iff {t : ℝ} : e t = 1 ↔ ∃ k : ℤ, t = (k:ℝ) := by
  constructor
  · intro ht
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp ht
    refine ⟨k,?_⟩
    have hi := congrArg Complex.im hk
    simp [Complex.mul_im,Complex.mul_re] at hi
    nlinarith [Real.pi_pos]
  · rintro ⟨k,rfl⟩
    exact e_int k

theorem e_nmul (t : ℝ) (n : ℕ) : e ((n:ℝ)*t) = (e t)^n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

/-- No-wrap orthogonality on a grid; just a finite geometric series. -/
theorem geom_orth (L : ℕ) (k : ℤ) (hk : |k| < (L:ℤ)) :
    (∑ j ∈ range L, e ((j:ℝ)/(L:ℝ)*(k:ℝ))) = if k=0 then (L:ℂ) else 0 := by
  have hLp : (0:ℝ)<L := by exact_mod_cast (show (0:ℤ)<(L:ℤ) from (abs_nonneg k).trans_lt hk)
  by_cases h0 : k=0
  · simp [h0,e_zero]
  · simp only [h0, if_false]
    let v := e ((k:ℝ)/(L:ℝ))
    have hv : v ≠ 1 := by
      intro hv
      obtain ⟨z,hz⟩ := e_one_iff.mp hv
      have hkr : |(k:ℝ)| < (L:ℝ) := by exact_mod_cast hk
      have hzr : |(z:ℝ)| < 1 := by
        rw [←hz, abs_div, abs_of_pos hLp]
        exact (div_lt_one hLp).mpr hkr
      have hzi : |z| < 1 := by exact_mod_cast hzr
      have hz0 : z=0 := by obtain ⟨_,_⟩ := abs_lt.mp hzi; omega
      rw [hz0, Int.cast_zero] at hz
      exact h0 (by exact_mod_cast (div_eq_zero_iff.mp hz).resolve_right hLp.ne')
    have hr : v^L = 1 := by
      dsimp only [v]; rw [← e_nmul]
      convert e_int k using 2
      field_simp
    have hg := geom_sum_mul v L
    rw [hr, sub_self] at hg
    have hg' := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hv)
    convert hg' using 1
    apply sum_congr rfl
    intro j _
    dsimp only [v]
    rw [←e_nmul]
    congr 1
    ring

noncomputable def trig (S : Finset ℤ) (F : ℤ → ℂ) (t : ℝ) :=
  ∑ k ∈ S, F k * e (-t*(k:ℝ))

/-- The constant coefficient of two translates, evaluated on a finite grid.
No torus integral is used. -/
theorem grid_translate (S : Finset ℤ) (F : ℤ → ℂ) (z : ℝ) (L : ℕ)
    (hL : ∀ k ∈ S, ∀ m ∈ S, |m-k| < (L:ℤ)) :
    (∑ j ∈ range L, trig S F ((j:ℝ)/L) * conj (trig S F ((j:ℝ)/L+z))) =
    (L:ℂ) * ∑ k ∈ S, (Complex.normSq (F k) : ℂ) * e (z*(k:ℝ)) := by
  classical
  let T (j : ℕ) (k m : ℤ) := (F k * conj (F m) * e (z*(m:ℝ))) * e ((j:ℝ)/L*((m-k:ℤ):ℝ))
  have hf (j : ℕ) : trig S F ((j:ℝ)/L) * conj (trig S F ((j:ℝ)/L+z)) =
      ∑ k ∈ S, ∑ m ∈ S, T j k m := by
    simp only [trig, map_sum, map_mul, conj_e]
    rw [sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    have hp : e (-((j:ℝ)/L)*(k:ℝ)) * e (-(-((j:ℝ)/L+z)*(m:ℝ))) =
        e (z*(m:ℝ)) * e ((j:ℝ)/L*((m-k:ℤ):ℝ)) := by
      rw [←e_add, ←e_add]; congr 1; push_cast; ring
    dsimp only [T]
    linear_combination (F k*conj (F m)) * hp
  simp_rw [hf]
  rw [sum_comm (s:=range L) (t:=S), mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm (s:=range L) (t:=S)]
  simp only [T, ←mul_sum]
  rw [sum_eq_single k]
  · rw [geom_orth L _ (hL k hk k hk), sub_self, if_pos rfl, Complex.mul_conj]
    ring
  · intro m hm hmk
    rw [geom_orth L _ (hL k hk m hm), if_neg (sub_ne_zero.mpr hmk), mul_zero]
  · exact fun hnot => (hnot hk).elim


/-- The complete sampled two-frequency midpoint identity for a single bounded-
support integer slot. Neither approximation nor generic-matrix hypotheses. -/
theorem actual_sample_gram (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x, x ∉ box N → f x = 0)
    (l z : ℝ) (L : ℕ) (hL : 4*N < L) :
    (∑ h ∈ box (2*N), e (l*(h:ℝ)) * ∑ j ∈ range L,
      (Complex.normSq (amb N f h ((j:ℝ)/L)) : ℂ) *
      (Complex.normSq (amb N f h ((j:ℝ)/L+z)) : ℂ)) =
    (L:ℂ) * ∑ p : Fin 2, e ((p.val:ℝ)*l) * pair (box (2*N) ×ˢ box (2*N))
      (mix (box N) (fun n => e ((l+z)*(n:ℝ))) (fun n => lift (mid f (p.val:ℤ) n)))
      (mix (box N) (fun n => e ((z-l)*(n:ℝ))) (fun n => lift (mid f (p.val:ℤ) n))) := by
  classical
  rw [←actual_transform_gram N f hf l z]
  unfold hTransform
  rw [sum_product, mul_sum]
  apply sum_congr rfl
  intro h _
  have hd : ∀ k ∈ box (2*N), ∀ m ∈ box (2*N), |m-k| < (L:ℤ) := by
    intro k hk m hm
    simp only [box,mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at hk hm
    apply abs_lt.mpr; omega
  have he (t : ℝ) : (Complex.normSq (amb N f h t) : ℂ) = trig (box (2*N)) (hess N f h) t :=
    amb_power _ _ hf _ _
  have hx (j : ℕ) : (Complex.normSq (amb N f h ((j:ℝ)/L)) : ℂ) *
      (Complex.normSq (amb N f h ((j:ℝ)/L+z)) : ℂ) =
      trig (box (2*N)) (hess N f h) ((j:ℝ)/L) * conj (trig (box (2*N)) (hess N f h) ((j:ℝ)/L+z)) := by
    simp only [←he, Complex.conj_ofReal]
  simp_rw [hx]
  rw [grid_translate _ _ _ _ hd]
  simp only [mul_sum, e_add]
  apply sum_congr rfl
  intro k _
  ring


/-- The positive one-frequency envelope used in the actual frame bound. -/
noncomputable def diag (N : ℕ) (f : ℤ → ℂ) (p : ℤ) (t : ℝ) :=
  energy (box (2*N) ×ˢ box (2*N))
    (mix (box N) (fun n => e (t*(n:ℝ))) (fun n => lift (mid f p n)))

/-- Actual sampled off-diagonal majorant, unnormalized. Dividing by `L*N^4`
gives the formula in the mathematical note, for `amb` normalized by `1/N`
and the two spatial counting measures normalized by `1/N`. -/
theorem actual_sample_bound (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x, x ∉ box N → f x = 0)
    (l z : ℝ) (L : ℕ) (hL : 4*N<L) :
    2*‖∑ h ∈ box (2*N), e (l*(h:ℝ)) * ∑ j ∈ range L,
      (Complex.normSq (amb N f h ((j:ℝ)/L)) : ℂ) *
      (Complex.normSq (amb N f h ((j:ℝ)/L+z)) : ℂ)‖ ≤
    (L:ℝ) * ∑ p : Fin 2, (diag N f p.val (l+z) + diag N f p.val (z-l)) := by
  rw [actual_sample_gram _ _ hf _ _ _ hL, norm_mul, Complex.norm_natCast]
  rw [mul_left_comm]
  gcongr
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [norm_mul, show ‖e ((p.val:ℝ)*l)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  exact two_pair_le _ _ _

/-- Packing the positive envelope at any finite set of frequencies by its
ordinary one-dimensional character Gram; no vector-valued large sieve needed. -/
theorem diag_packing (N : ℕ) (f : ℤ → ℂ) (p : ℤ) (T : Finset ℝ) (L : ℝ) (hpos : 0 ≤ L)
    (hL : ∀ t ∈ T, (∑ u ∈ T, ‖∑ n ∈ box N, e ((u-t)*(n:ℝ))‖) ≤ L) :
    (∑ t ∈ T, diag N f p t) ≤ L * ∑ n ∈ box N, energy (box (2*N) ×ˢ box (2*N)) (lift (mid f p n)) := by
  classical
  let g (t : ℝ) (n : ℤ) := conj (e (t*(n:ℝ)))
  have hchar (t u : ℝ) : pair (box N) (g t) (g u) = ∑ n ∈ box N, e ((u-t)*(n:ℝ)) := by
    unfold pair
    apply sum_congr rfl
    intro n _
    simp only [g, conj_e, ←e_add]
    congr 1
    ring
  unfold diag energy
  rw [sum_comm]
  conv_rhs => rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro xy _
  let F (n : ℤ) := lift (mid f p n) xy
  have he (t : ℝ) : mix (box N) (fun n => e (t*(n:ℝ))) (fun n => lift (mid f p n)) xy =
      pair (box N) F (g t) := by
    unfold mix pair
    apply sum_congr rfl
    intro n _
    simp only [g,Complex.conj_conj,F]
    ring
  simp_rw [he]
  apply finite_bessel (box N) T g F L _ hpos
  simpa only [hchar] using hL

/-- A one-sided obstruction when all positive roots are 1 modulo a modulus
larger than twice the leg: no nontrivial chart tuple can survive. -/
theorem residue_gate_false {q u v x y z s M : ℤ} (hv : 0 < v) (hm : 2*v < M)
    (hx : M ∣ x-1) (hy : M ∣ y-1) (hz : M ∣ z-1) (hs : M ∣ s-1)
    (h₁ : q*z=u*x+v*y) (h₂ : q*s=(-v)*x+u*y) : False := by
  obtain ⟨X,hX⟩ := hx; obtain ⟨Y,hY⟩ := hy
  obtain ⟨Z,hZ⟩ := hz; obtain ⟨W,hW⟩ := hs
  have hd : M ∣ 2*v := by
    refine ⟨q*(Z-W)-(u+v)*X-(v-u)*Y,?_⟩
    linear_combination -h₁+h₂-(u+v)*hX-(v-u)*hY+q*hZ-q*hW
  have hp : 0 < 2*v := by omega
  exact (not_le_of_gt hm) (Int.le_of_dvd hp hd)

end MidpointCombGram773
