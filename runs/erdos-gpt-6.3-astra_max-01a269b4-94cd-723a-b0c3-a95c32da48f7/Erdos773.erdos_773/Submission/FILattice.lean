import Submission.FourierData

/-! # Detecting the three-form lattice by finite characters

After removing the gcd from the parameter pair, Bézout for the squares
of the primitive coordinates gives two integral linear forms. On the
plane of solutions they recover the two parameters, scaled by twice the
gcd. This allows direct character averaging over two congruences, with
no loss from counting admissible residue classes.
-/

noncomputable section
open Finset
namespace E773.FI
namespace Lattice

variable {r n T l : ℕ} {p : ZZ} {f g h : Fn}

def xyz (p a : ZZ) : Triple := (P1 p a, P2 p a, P3 p a)

def lin (A t : Triple) : ℤ := A.1 * t.1 + A.2.1 * t.2.1 + A.2.2 * t.2.2

def plane (p : ZZ) : Triple := (-pyU p, pyV p, pyW p)

abbrev passes (p : ZZ) (l : ℕ) (A B t : Triple) : Prop :=
  lin (plane p) t = 0 ∧ (l:ℤ) ∣ lin A t ∧ (l:ℤ) ∣ lin B t

lemma on_plane (p a : ZZ) : lin (plane p) (xyz p a) = 0 := by
  simp only [lin, plane, xyz, P1, P2, P3, pyU, pyV, pyW]
  ring

lemma xyz_inj (hw : pyW p ≠ 0) : Function.Injective (xyz p) := by
  have hc : p.1 ≠ 0 := by intro e; simp [pyW, e] at hw
  have hd : p.2 ≠ 0 := by intro e; simp [pyW, e] at hw
  intro a b hab
  have hx : P1 p a = P1 p b := congrArg Prod.fst hab
  have hy : P2 p a = P2 p b := congrArg (fun t => t.2.1) hab
  unfold P1 at hx
  unfold P2 at hy
  exact Prod.ext (mul_left_cancel₀ hc (by omega)) (mul_left_cancel₀ hd (by omega))

/-- The two auxiliary rows have denominator `2*d` when used as inverse
coordinates. The plane equation is essential for the converse. -/
lemma selectors_aux {d : ℕ} {u v s t : ℤ} (hd : 0 < d) (hw : pyW p ≠ 0)
    (hc : p.1 = u * d) (he : p.2 = v * d) (hst : s*u^2 + t*v^2 = 1) :
    ∃ A B : Triple, ∀ q, passes p (2*d) A B q ↔ ∃ a, xyz p a = q := by
  let A : Triple := (u*(s-t), u*(s+t), 2*t*v)
  let B : Triple := (v*(t-s), -v*(s+t), 2*s*u)
  refine ⟨A, B, fun q => ?_⟩
  constructor
  · rintro ⟨hq, ⟨a,ha⟩, ⟨b,hb⟩⟩
    have hq' : -(u^2+v^2)*q.1 + (u^2-v^2)*q.2.1 + 2*u*v*q.2.2 = 0 := by
      apply mul_left_cancel₀ (show (d:ℤ)^2 ≠ 0 by positivity)
      simp only [lin, plane, pyU, pyV, pyW, hc, he] at hq
      linear_combination hq
    have hx : P1 p (a,b) + P2 p (a,b) = q.1 + q.2.1 := by
      calc
        _ = u * lin A q := by rw [ha]; simp only [P1, P2, hc, Nat.cast_mul, Nat.cast_ofNat]; ring
        _ = _ := by simp only [lin, A]; linear_combination (q.1+q.2.1) * hst + t * hq'
    have hy : P1 p (a,b) - P2 p (a,b) = q.1 - q.2.1 := by
      calc
        _ = v * lin B q := by rw [hb]; simp only [P1, P2, he, Nat.cast_mul, Nat.cast_ofNat]; ring
        _ = _ := by simp only [lin, B]; linear_combination (q.1-q.2.1) * hst + s * hq'
    have h1 : P1 p (a,b) = q.1 := by omega
    have h2 : P2 p (a,b) = q.2.1 := by omega
    refine ⟨(a,b), Prod.ext h1 (Prod.ext h2 ?_)⟩
    change P3 p (a,b) = q.2.2
    apply mul_left_cancel₀ hw
    have hz := on_plane p (a,b)
    simp only [lin, plane, xyz, h1, h2] at hz hq
    linear_combination hz - hq
  · rintro ⟨a, rfl⟩
    refine ⟨on_plane p a, ⟨a.1, ?_⟩, ⟨a.2, ?_⟩⟩
    · simp only [lin, A, xyz, P1, P2, P3, hc, he, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination (2*d*a.1)*hst
    · simp only [lin, B, xyz, P1, P2, P3, hc, he, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination (2*d*a.2)*hst

lemma selectors (hw : pyW p ≠ 0) :
    0 < 2*p.1.gcd p.2 ∧ ∃ A B : Triple, ∀ q,
      passes p (2*p.1.gcd p.2) A B q ↔ ∃ a, xyz p a = q := by
  have hd := Int.gcd_pos_of_ne_zero_right p.1 (show p.2 ≠ 0 by intro e; simp [pyW, e] at hw)
  obtain ⟨u, v, huv, hc, he⟩ := Int.exists_gcd_one hd
  have hcop : IsCoprime (u^2) (v^2) := (Int.isCoprime_iff_gcd_eq_one.mpr huv).pow
  obtain ⟨s, t, hst⟩ := hcop
  exact ⟨by positivity, selectors_aux hd hw hc he hst⟩

/-! ### Restriction to the support -/

def cube (n : ℕ) : Finset Triple := bs n ×ˢ bs n ×ˢ bs n

def wt (f g h : Fn) (q : Triple) : ℂ := f q.1 * star (g q.2.1) * star (h q.2.2)

lemma sq_le_pyU (hp : r ≤ max p.1.natAbs p.2.natAbs) : (r:ℤ)^2 ≤ pyU p := by
  unfold pyU
  rcases le_max_iff.mp hp with hc | hd
  · have h : (r:ℤ) ≤ |p.1| := by rw [← Int.natCast_natAbs]; exact_mod_cast hc
    exact (pow_le_pow_left₀ (by positivity) h 2).trans (by
      rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
  · have h : (r:ℤ) ≤ |p.2| := by rw [← Int.natCast_natAbs]; exact_mod_cast hd
    exact (pow_le_pow_left₀ (by positivity) h 2).trans (by
      rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))

lemma in_box (hr : 1 ≤ r) (hT : 10*n ≤ r*T) (hp : p ∈ shell r)
    {a : ZZ} (ha : xyz p a ∈ cube n) : a ∈ box T := by
  have h23 := mem_product.mp (mem_product.mp ha).2
  have hs (x : ℤ) (hx : x ∈ bs n) : x^2 ≤ (n:ℤ)^2 :=
    sq_le_sq.mpr ((mem_bs_abs.mp hx).trans (le_abs_self _))
  have hT' : 2 * (n:ℤ) ≤ r * (T:ℤ) := by exact_mod_cast (show 2*n ≤ r*T by omega)
  have hab : pyU a ≤ (T:ℤ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℤ)^2 by positivity)
    calc
      _ ≤ pyU p * pyU a := mul_le_mul_of_nonneg_right (sq_le_pyU (mem_shell.mp hp).1)
        (by unfold pyU; positivity)
      _ = P2 p a ^ 2 + P3 p a ^ 2 := (P1_sq_add_P4_sq p a).symm.trans (Pyth p a)
      _ ≤ (n:ℤ)^2 + (n:ℤ)^2 := add_le_add (hs _ h23.1) (hs _ h23.2)
      _ ≤ (2 * (n:ℤ))^2 := by nlinarith only [sq_nonneg (n:ℤ)]
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hT' 2
  have hm := (sq_le_pyU (p := a) le_rfl).trans hab
  apply mem_box_max.mpr
  exact_mod_cast (le_of_sq_le_sq hm (by positivity))

lemma tri_reindex (hr : 1 ≤ r) (hT : 10*n ≤ r*T) (hp : p ∈ shell r) (hw : pyW p ≠ 0)
    (hf : Supported n f) (hg : Supported n g) (hh : Supported n h)
    {A B : Triple} (hsel : ∀ q, passes p l A B q ↔ ∃ a, xyz p a = q) :
    tri T p f g h = ∑ q ∈ cube n, if passes p l A B q then wt f g h q else 0 := by
  let S := (box T).filter (fun a => xyz p a ∈ cube n)
  have hS : tri T p f g h = ∑ a ∈ S, wt f g h (xyz p a) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro a ha hn
    have hq : xyz p a ∉ cube n := fun ha' => hn (mem_filter.mpr ⟨ha,ha'⟩)
    by_cases h1 : P1 p a ∈ bs n
    · by_cases h2 : P2 p a ∈ bs n
      · have h3 : P3 p a ∉ bs n := fun h3 => hq (mem_product.mpr ⟨h1,mem_product.mpr ⟨h2,h3⟩⟩)
        simp [wt, xyz, hh _ h3]
      · simp [wt, xyz, hg _ h2]
    · simp [wt, xyz, hf _ h1]
  rw [hS, ← sum_filter]
  refine sum_bij (fun a _ => xyz p a) ?_ (fun _ _ _ _ e => xyz_inj hw e) ?_ (fun _ _ => rfl)
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, (hsel _).mpr ⟨a,rfl⟩⟩
  · intro q hq
    obtain ⟨hq, hp'⟩ := mem_filter.mp hq
    obtain ⟨a,rfl⟩ := (hsel q).mp hp'
    exact ⟨a, mem_filter.mpr ⟨in_box hr hT hp hq, hq⟩, rfl⟩

/-! ### The exact character averages -/

lemma geom {m : ℕ} (hm : 0 < m) (z : ℤ) :
    ∑ j ∈ range m, e ((j:ℝ)/m * z) = if (m:ℤ) ∣ z then (m:ℂ) else 0 := by
  have h0 : (m:ℝ) ≠ 0 := by positivity
  have term (j : ℕ) : e ((j:ℝ)/m * z) = e ((z:ℝ)/m) ^ j := by
    rw [← e_nat_mul]; congr 1; ring
  simp_rw [term]
  split_ifs with hz
  · obtain ⟨a,ha⟩ := hz
    rw [ha, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ h0, e_intCast]
    simp
  · have hne : e ((z:ℝ)/m) ≠ 1 := by
      intro he
      obtain ⟨a,ha⟩ := (e_eq_one_iff _).mp he
      apply hz
      refine ⟨a, ?_⟩
      exact_mod_cast ((div_eq_iff h0).mp ha).trans (mul_comm _ _)
    have hpow : e ((z:ℝ)/m) ^ m = 1 := by
      rw [← e_nat_mul, mul_div_cancel₀ _ h0, e_intCast]
    exact (mul_eq_zero.mp ((geom_sum_mul _ m).trans (sub_eq_zero.mpr hpow))).resolve_right
      (sub_ne_zero.mpr hne)

lemma range_pair (J L : ℕ) (F : ℕ → ℂ) :
    ∑ j ∈ range J, ∑ k ∈ range L, F (J*k+j) = ∑ i ∈ range (J*L), F i := by
  rw [sum_comm]
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, Nat.mul_succ, sum_range_add, ih]

def points (n : ℕ) (p : ZZ) := range (grid n) ×ˢ range (scaleLen p)

def modes (l : ℕ) := range l ×ˢ range l

def indices (n : ℕ) (p : ZZ) (l : ℕ) := modes l ×ˢ points n p

lemma angle_geom {z : ℤ} (hz : z.natAbs < grid n * scaleLen p) :
    ∑ jk ∈ points n p, e (angle n p jk.1 jk.2 * z) =
      if z = 0 then (grid n:ℂ) * scaleLen p else 0 := by
  have hm : 0 < grid n * scaleLen p := lt_of_le_of_lt (Nat.zero_le _) hz
  have hJ : 0 < grid n := by unfold grid; omega
  have hL : 0 < scaleLen p := Nat.pos_of_mul_pos_left hm
  have ha (j k : ℕ) : angle n p j k = ((↑(grid n*k+j) : ℝ) / ↑(grid n * scaleLen p)) := by
    unfold angle
    push_cast
    field_simp
  have hd : (↑(grid n * scaleLen p) : ℤ) ∣ z ↔ z = 0 := by
    exact ⟨fun h => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa only [Int.natAbs_natCast] using hz),
      fun h => h.symm ▸ dvd_zero _⟩
  rw [points, sum_product]
  simp only [ha]
  rw [range_pair _ _ (fun i => e ((i:ℝ) / ↑(grid n * scaleLen p) * z)), geom hm]
  simp only [hd]
  rw [Nat.cast_mul]

lemma plane_lt (hL : 0 < scaleLen p) {q : Triple} (hq : q ∈ cube n) :
    (lin (plane p) q).natAbs < grid n * scaleLen p := by
  obtain ⟨hx, hy, hz⟩ := show q.1 ∈ bs n ∧ q.2.1 ∈ bs n ∧ q.2.2 ∈ bs n by
    simpa only [cube, mem_product] using hq
  have bound (c x : ℤ) (hc : c.natAbs ∣ scaleLen p) (h : x ∈ bs n) :
      (c*x).natAbs ≤ scaleLen p * n := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Nat.le_of_dvd hL hc) (mem_bs.mp h)
  have hu : (-pyU p).natAbs ∣ scaleLen p := by
    rw [Int.natAbs_neg]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hv : (pyV p).natAbs ∣ scaleLen p := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hw : (pyW p).natAbs ∣ scaleLen p := dvd_mul_left _ _
  simp only [lin, plane]
  refine lt_of_le_of_lt ((Int.natAbs_add_le _ _).trans (Nat.add_le_add
    ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (bound _ _ hu hx) (bound _ _ hv hy)))
    (bound _ _ hw hz))) ?_
  unfold grid
  nlinarith only [hL, Nat.zero_le (scaleLen p * n)]

abbrev Idx := (ℕ × ℕ) × ℕ × ℕ

def kernel (n : ℕ) (p : ZZ) (l : ℕ) (A B : Triple) (i : Idx) (q : Triple) : ℂ :=
  (e ((i.1.1:ℝ)/l * lin A q) * e ((i.1.2:ℝ)/l * lin B q)) *
    e (angle n p i.2.1 i.2.2 * lin (plane p) q)

lemma kernel_sum (hL : 0 < scaleLen p) (hl : 0 < l) (A B : Triple)
    {q : Triple} (hq : q ∈ cube n) :
    ∑ i ∈ indices n p l, kernel n p l A B i q =
      if passes p l A B q then (l:ℂ)^2 * ((grid n:ℂ) * scaleLen p) else 0 := by
  rw [indices, sum_product]
  simp only [kernel]
  rw [← sum_mul_sum, angle_geom (plane_lt hL hq), modes, sum_product]
  simp only
  rw [← sum_mul_sum, geom hl, geom hl]
  by_cases he : lin (plane p) q = 0 <;> by_cases ha : (l:ℤ) ∣ lin A q <;>
    by_cases hb : (l:ℤ) ∣ lin B q <;> simp [passes, he, ha, hb, sq]

/-! ### Factoring the character sum -/

def shift (l : ℕ) (s : ℕ × ℕ) (x y : ℤ) : ℝ := (s.1:ℝ)/l * x + (s.2:ℝ)/l * y

def shifts (l : ℕ) (A B : Triple) (s : ℕ × ℕ) : ℝ × ℝ × ℝ :=
  (shift l s (-A.1) (-B.1), shift l s A.2.1 B.2.1, shift l s A.2.2 B.2.2)

lemma shift_int (hl : 0 < l) (s : ℕ × ℕ) (x y : ℤ) :
    ∃ z : ℤ, (l:ℝ) * shift l s x y = z := by
  have h0 : (l:ℝ) ≠ 0 := by positivity
  refine ⟨s.1 * x + s.2 * y, ?_⟩
  simp only [shift, mul_add, ← mul_assoc, mul_div_cancel₀ _ h0,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]

def spec (n : ℕ) (p : ZZ) (f g h : Fn) (a : ℝ × ℝ × ℝ) (jk : ℕ × ℕ) : ℂ :=
  ft n f (a.1 + (pyU p:ℝ) * angle n p jk.1 jk.2) *
  star (ft n g (a.2.1 + (pyV p:ℝ) * angle n p jk.1 jk.2)) *
  star (ft n h (a.2.2 + (pyW p:ℝ) * angle n p jk.1 jk.2))

lemma expand_ft (hn : 0 < n) (f g h : Fn) (a b c : ℝ) :
    (n:ℂ)^3 * (ft n f a * star (ft n g b) * star (ft n h c)) =
      ∑ q ∈ cube n, wt f g h q * (e (-(a*q.1)) * e (b*q.2.1) * e (c*q.2.2)) := by
  have raw (F : Fn) (x : ℝ) :
      (n:ℂ) * ft n F x = ∑ i ∈ bs n, F i * e (-(x*i)) := by
    rw [ft, mul_inv_cancel_left₀ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')]
  calc
    _ = ((n:ℂ) * ft n f a) * (star ((n:ℂ) * ft n g b) * star ((n:ℂ) * ft n h c)) := by
      simp only [star_mul, star_natCast]; ring
    _ = _ := by
      simp only [raw, star_sum, sum_mul_sum, cube, sum_product]
      simp only [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      simp only [wt, star_mul, ← e_neg, neg_neg]
      ring

lemma expand_spec (hn : 0 < n) (p : ZZ) (l : ℕ) (A B : Triple) (f g h : Fn) (i : Idx) :
    (n:ℂ)^3 * spec n p f g h (shifts l A B i.1) i.2 =
      ∑ q ∈ cube n, wt f g h q * kernel n p l A B i q := by
  rw [spec, expand_ft hn]
  refine sum_congr rfl fun q _ => congrArg (wt f g h q * ·) ?_
  simp only [kernel, ← e_add]
  congr 1
  simp only [shifts, shift, lin, plane, Int.cast_add, Int.cast_mul, Int.cast_neg]
  ring

/-- Both congruences and the full plane equation are enforced exactly. -/
lemma inversion (hr : 1 ≤ r) (hn : 0 < n) (hT : 10*n ≤ r*T) (hp : p ∈ shell r)
    (hw : pyW p ≠ 0) (hL : 0 < scaleLen p) (hl : 0 < l)
    (hf : Supported n f) (hg : Supported n g) (hh : Supported n h)
    {A B : Triple} (hsel : ∀ q, passes p l A B q ↔ ∃ a, xyz p a = q) :
    (l:ℂ)^2 * ((grid n:ℂ) * scaleLen p) * tri T p f g h =
      (n:ℂ)^3 * ∑ i ∈ indices n p l, spec n p f g h (shifts l A B i.1) i.2 := by
  rw [tri_reindex hr hT hp hw hf hg hh hsel, mul_sum, mul_sum]
  simp_rw [expand_spec hn]
  rw [sum_comm (s := indices n p l)]
  refine sum_congr rfl fun q hq => ?_
  rw [← mul_sum, kernel_sum hL hl A B hq]
  split_ifs <;> ring

lemma max_scan (hl : 0 < l) (n : ℕ) (p : ZZ) (A B : Triple) (f g h : Fn) :
    ∃ s : ℕ × ℕ, ‖∑ i ∈ indices n p l, spec n p f g h (shifts l A B i.1) i.2‖ ≤
      (l:ℝ)^2 * scan n p f g h (shifts l A B s).1 (shifts l A B s).2.1 (shifts l A B s).2.2 := by
  let F (s : ℕ × ℕ) := scan n p f g h (shifts l A B s).1 (shifts l A B s).2.1 (shifts l A B s).2.2
  have hnorm (s : ℕ × ℕ) : ∑ jk ∈ points n p, ‖spec n p f g h (shifts l A B s) jk‖ = F s := by
    simp only [spec, points, sum_product, norm_mul, norm_star, F, scan]
  have hne := nonempty_range_iff.mpr hl.ne'
  obtain ⟨s, -, hs⟩ := exists_max_image (modes l) F (hne.product hne)
  refine ⟨s, (norm_sum_le _ _).trans ?_⟩
  rw [indices, sum_product]
  simp only [hnorm]
  refine (sum_le_card_nsmul _ F _ hs).trans_eq ?_
  simp only [modes, card_product, card_range, nsmul_eq_mul, Nat.cast_mul, sq, F]

lemma exists_scan (hr : 1 ≤ r) (hn : 0 < n) (hT : 10*n ≤ r*T) (hp : p ∈ shell r)
    (hw : pyW p ≠ 0) (hL : 0 < scaleLen p) (hl : 0 < l)
    (hf : Supported n f) (hg : Supported n g) (hh : Supported n h)
    {A B : Triple} (hsel : ∀ q, passes p l A B q ↔ ∃ a, xyz p a = q) :
    ∃ a b c : ℝ, (∃ x : ℤ, (l:ℝ)*a = x) ∧ (∃ y : ℤ, (l:ℝ)*b = y) ∧ (∃ z : ℤ, (l:ℝ)*c = z) ∧
      (grid n:ℝ) * scaleLen p * ‖tri T p f g h‖ ≤ (n:ℝ)^3 * scan n p f g h a b c := by
  obtain ⟨s,hs⟩ := max_scan hl n p A B f g h
  refine ⟨(shifts l A B s).1, (shifts l A B s).2.1, (shifts l A B s).2.2,
    shift_int hl s _ _, shift_int hl s _ _, shift_int hl s _ _, ?_⟩
  have he := congrArg norm (inversion hr hn hT hp hw hL hl hf hg hh hsel)
  simp only [norm_mul, norm_pow, Complex.norm_natCast] at he
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ)^2 by positivity)
  rw [← mul_assoc, he]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq (mul_left_comm _ _ _)

end Lattice

open E773.FI.Lattice in
/-- A large three-form sum gives a large Fourier scan, with three rational
shifts of common denominator at most twice the parameter gcd. -/
theorem tri_to_scan {r n T : ℕ} {p : ZZ} {f g h : Fn}
    (hr : 1 ≤ r) (hn : 0 < n) (hT : 10*n ≤ r*T) (hp : p ∈ shell r)
    (hv : pyV p ≠ 0) (hw : pyW p ≠ 0)
    (hf : Supported n f) (hg : Supported n g) (hh : Supported n h) :
    ∃ a b c : ℝ, ∃ l : ℕ, 0 < l ∧ l ≤ 2*p.1.gcd p.2 ∧
      (∃ x : ℤ, (l:ℝ)*a = x) ∧ (∃ y : ℤ, (l:ℝ)*b = y) ∧ (∃ z : ℤ, (l:ℝ)*c = z) ∧
      (grid n:ℝ) * (scaleLen p:ℝ) * ‖tri T p f g h‖ ≤ (l:ℝ)^3 * (n:ℝ)^3 * scan n p f g h a b c := by
  have hu : 0 < pyU p := lt_of_lt_of_le (by positivity) (sq_le_pyU (mem_shell.mp hp).1)
  have hL : 0 < scaleLen p := Nat.mul_pos
    (Nat.mul_pos (Int.natAbs_pos.mpr hu.ne') (Int.natAbs_pos.mpr hv)) (Int.natAbs_pos.mpr hw)
  obtain ⟨hl,A,B,hsel⟩ := selectors hw
  obtain ⟨a,b,c,ha,hb,hc,hscan⟩ := exists_scan hr hn hT hp hw hL hl hf hg hh hsel
  refine ⟨a,b,c,_,hl,le_rfl,ha,hb,hc,hscan.trans ?_⟩
  rw [mul_assoc]
  exact le_mul_of_one_le_left ((by positivity : 0 ≤ (grid n:ℝ) * scaleLen p * ‖tri T p f g h‖).trans hscan)
    (one_le_pow₀ (by exact_mod_cast hl))

end E773.FI
