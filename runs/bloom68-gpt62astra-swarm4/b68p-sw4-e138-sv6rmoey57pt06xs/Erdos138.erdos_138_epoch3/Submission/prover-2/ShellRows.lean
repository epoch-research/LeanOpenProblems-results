import Submission.ShellBase

/-!
# Three-point geometry of the fine correction addresses

The phases of a physical window are affine *before* reduction modulo one. A
cross-multiplied second difference at three integer times is therefore an
integer after reduction. Inside one sufficiently narrow raw box it has absolute value less
than one, so it vanishes. Multiplication by `L` is affine on each raw cell, as
`L ∣ q`; adjacent scaled phases then give the ordinary radix digits.
-/

namespace SC138

noncomputable section
open Finset

/-- A physical phase along a window is an actual real affine function. -/
theorem phases_point {m k : ℕ} (R a d : ℕ) (t : Fin k) (i : Fin m) :
    phases R (point a d t) i = phases R a i + (t : ℝ) * phases R d i := by
  unfold phases point
  push_cast
  ring

/-- Scaled version of `phases_point`. No assumptions on the parameters are needed. -/
theorem scaled_phases_point {m k : ℕ} (L R a d : ℕ) (t : Fin k) (i : Fin m) :
    (L : ℝ) * phases R (point a d t) i =
      (L : ℝ) * phases R a i + (t : ℝ) * ((L : ℝ) * phases R d i) := by
  rw [phases_point]; ring

/-- The scaled phase has natural numerator `L*n` and denominator `R^(i+1)`. -/
theorem scaled_phases_eq_div {m : ℕ} (L R n : ℕ) (i : Fin m) :
    (L : ℝ) * phases R n i = ((L*n : ℕ) : ℝ) / (R : ℝ)^(i.val+1) := by
  simp only [phases, Nat.cast_mul, mul_div_assoc]

/-- All scaled phases lie on the same mesh of denominator `R^m`. -/
theorem scaled_phase_grid {m L R n : ℕ} (hR : 0 < R) (i : Fin m) :
    ∃ z : ℤ, ((R^m : ℕ) : ℝ) * Int.fract ((L : ℝ) * phases R n i) = z := by
  let D := R ^ (i.val+1)
  let C := R ^ (m-(i.val+1))
  have hm : i.val + 1 + (m - (i.val+1)) = m := by omega
  have hfac : R^m = D*C := by dsimp [D,C]; rw [← pow_add, hm]
  have hD : (D : ℝ) ≠ 0 := by dsimp [D]; positivity
  have hy : (L : ℝ) * phases R n i = ((L*n : ℕ) : ℝ) / (D : ℝ) := by
    simp only [scaled_phases_eq_div, D, Nat.cast_pow]
  refine ⟨(C : ℤ) * (((L*n)%D : ℕ) : ℤ), ?_⟩
  rw [hy, Int.fract_div_natCast_eq_div_natCast_mod, hfac]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

/-- The `i`-th radix digit is the scaled phase at `i+1`, multiplied by the
base, minus the scaled phase at `i` (zero for the lowest digit). -/
theorem digi_from_phases {m L R n : ℕ} (hR : 0 < R) (i : Fin m) :
    (digi L R n i : ℝ) = (R : ℝ) * Int.fract ((L : ℝ) * phases R n i) -
      Int.fract (((L*n : ℕ) : ℝ) / (R : ℝ)^i.val) := by
  let x := ((L*n : ℕ) : ℝ) / (R : ℝ)^i.val
  have hx : ⌊x⌋ = (((L*n) / (R^i.val) : ℕ) : ℤ) := by
    unfold x
    rw [← Nat.cast_pow, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]
  have hy : (L : ℝ) * phases R n i = x / R := by
    simp only [scaled_phases_eq_div, x, pow_succ, div_div]
  have hd : digi L R n i = ⌊x⌋ % (R : ℤ) := by
    rw [hx]; exact Int.natCast_emod _ _
  have hRx : (R : ℝ) * (x / R) = x := by
    rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hR.ne')]
  change (digi L R n i : ℝ) = _ - Int.fract x
  rw [hd, hy]
  simp only [Int.fract, Int.emod_def, Int.floor_div_natCast, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, mul_sub, hRx]
  ring

/-- The digit vector consists of ordinary digits in `[0,R)`. -/
theorem digi_mem_range {m L R n : ℕ} (hR : 0 < R) (i : Fin m) :
    0 ≤ digi L R n i ∧ digi L R n i < (R : ℤ) :=
  ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ hR)⟩

/-- The lower phase of a digit is either identically zero or is itself a
coordinate of the scaled physical phase vector, with the same index for all `n`. -/
private theorem lower_phase_cases {m L R : ℕ} (i : Fin m) :
    (∀ n : ℕ, Int.fract (((L*n : ℕ) : ℝ) / (R : ℝ)^i.val) = 0) ∨
      ∃ j : Fin m, ∀ n : ℕ, Int.fract (((L*n : ℕ) : ℝ) / (R : ℝ)^i.val) =
        Int.fract ((L : ℝ) * phases R n j) := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => left; intro n; rw [pow_zero, div_one, Int.fract_natCast]
  | succ j =>
    right
    exact ⟨⟨j, by omega⟩, fun n => by rw [scaled_phases_eq_div]⟩

/-- Any homogeneous relation between two differences of the whole scaled
phase vector transfers to the two differences of the digit vector. -/
theorem digi_affine_relation {m L R n p r : ℕ} (hR : 0 < R) {u v : ℝ}
    (hY : ∀ i : Fin m, u * (Int.fract ((L : ℝ) * phases R p i) -
      Int.fract ((L : ℝ) * phases R n i)) = v * (Int.fract ((L : ℝ) * phases R r i) -
      Int.fract ((L : ℝ) * phases R n i))) (i : Fin m) :
    u * ((digi L R p i : ℝ) - (digi L R n i : ℝ)) =
      v * ((digi L R r i : ℝ) - (digi L R n i : ℝ)) := by
  have hlow : u * (Int.fract (((L*p : ℕ) : ℝ) / (R : ℝ)^i.val) -
      Int.fract (((L*n : ℕ) : ℝ) / (R : ℝ)^i.val)) =
      v * (Int.fract (((L*r : ℕ) : ℝ) / (R : ℝ)^i.val) -
      Int.fract (((L*n : ℕ) : ℝ) / (R : ℝ)^i.val)) := by
    rcases lower_phase_cases (L := L) (R := R) i with h | ⟨j, h⟩
    · simp only [h, sub_self, mul_zero]
    · simpa only [h] using hY j
  simp only [digi_from_phases hR]
  linear_combination (R : ℝ) * (hY i) - hlow

/-- Slow-branch interface: affine real lifts of every scaled fractional phase
give affine **integer** digits, with their genuine first digit difference as slope. -/
theorem digi_affine_of_phases_affine {k m R L : ℕ} (hR : 0 < R) (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hY : ∀ i : Fin m, ∃ x z : ℝ, ∀ t : Fin k,
      Int.fract ((L : ℝ) * phases R (n t) i) = x + (t : ℝ) * z)
    (t : Fin k) (i : Fin m) :
    digi L R (n t) i = digi L R (n ⟨0, by omega⟩) i + (t : ℤ) *
      (digi L R (n ⟨1, by omega⟩) i - digi L R (n ⟨0, by omega⟩) i) := by
  let o : Fin k := ⟨0, by omega⟩
  let e : Fin k := ⟨1, by omega⟩
  have hrel := digi_affine_relation (m := m) (L := L) (n := n o) (p := n t) (r := n e) hR
    (u := 1) (v := (t : ℝ)) (fun j => by
      obtain ⟨x, z, hj⟩ := hY j
      simp only [hj, o, e, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
      ring) i
  have he : (digi L R (n t) i : ℝ) = (digi L R (n o) i : ℝ) + (t : ℝ) *
      ((digi L R (n e) i : ℝ) - (digi L R (n o) i : ℝ)) := by linarith only [hrel]
  exact_mod_cast he

/-- A raw cell of width `1/q` is contained in a single branch of
`x ↦ fract (L*x)` when `L ∣ q`. -/
theorem floor_scaled_eq_of_raw_eq {L q : ℕ} (hq : 0 < q) (hLq : L ∣ q)
    {x y : ℝ} (h : ⌊(q : ℝ)*x⌋ = ⌊(q : ℝ)*y⌋) : ⌊(L : ℝ)*x⌋ = ⌊(L : ℝ)*y⌋ := by
  obtain ⟨c, hc⟩ := hLq
  have hc0 : c ≠ 0 := by rintro rfl; simp_all
  have hs (z : ℝ) : ⌊(q : ℝ)*z⌋ / (c : ℤ) = ⌊(L : ℝ)*z⌋ := by
    rw [show (q : ℝ)*z = (c : ℝ)*((L : ℝ)*z) by rw [hc, Nat.cast_mul]; ring]
    exact Int.natCast_mul_floor_div_cancel hc0 _
  rw [← hs x, ← hs y, h]

/-- On a fixed raw cell, differences of scaled fractional phases are `L`
times differences of raw fractional phases. -/
theorem scaled_fract_sub_of_raw_eq {L q : ℕ} (hq : 0 < q) (hLq : L ∣ q)
    {x y : ℝ} (h : ⌊(q : ℝ)*Int.fract x⌋ = ⌊(q : ℝ)*Int.fract y⌋) :
    Int.fract ((L : ℝ)*x) - Int.fract ((L : ℝ)*y) =
      (L : ℝ) * (Int.fract x - Int.fract y) := by
  have hf (z : ℝ) : Int.fract ((L : ℝ)*z) = Int.fract ((L : ℝ)*Int.fract z) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨(L : ℤ)*⌊z⌋, ?_⟩
    simp only [Int.fract, Int.cast_mul, Int.cast_natCast]; ring
  rw [hf x, hf y]
  change (L : ℝ)*Int.fract x - (⌊(L : ℝ)*Int.fract x⌋ : ℝ) -
    ((L : ℝ)*Int.fract y - (⌊(L : ℝ)*Int.fract y⌋ : ℝ)) = _
  rw [floor_scaled_eq_of_raw_eq hq hLq h]; ring

/-- On any one raw row of a rotation, three fractional phases obey the
cross-multiplied affine relation. No denominator, primitivity or consecutive-return
hypothesis is needed, nor even an ordering of the three times. -/
theorem rawTrace_three_point {k q : ℕ} (hq : 2*k < q) (x z : ℝ) {s t u : Fin k}
    (hst : rawTrace k q x z s = rawTrace k q x z t)
    (hsu : rawTrace k q x z s = rawTrace k q x z u) :
    ((u : ℝ) - (s : ℝ)) * (Int.fract (x+(t : ℝ)*z) - Int.fract (x+(s : ℝ)*z)) =
      ((t : ℝ) - (s : ℝ)) * (Int.fract (x+(u : ℝ)*z) - Int.fract (x+(s : ℝ)*z)) := by
  let y (v : Fin k) := x + (v : ℝ)*z
  let Δ (v : Fin k) := Int.fract (y v) - Int.fract (y s)
  let g (v : Fin k) : ℤ := (v : ℤ) - (s : ℤ)
  let E : ℤ := g t * (⌊y u⌋ - ⌊y s⌋) - g u * (⌊y t⌋ - ⌊y s⌋)
  have he : (E : ℝ) = (g u : ℝ)*Δ t - (g t : ℝ)*Δ u := by
    dsimp only [E, g, Δ, y, Int.fract]
    push_cast; ring
  have hd (v : Fin k) (h : rawTrace k q x z s = rawTrace k q x z v) :
      |(q : ℝ)*Δ v| ≤ 1 := by
    have h' : |(q : ℝ)*Int.fract (y v) - (q : ℝ)*Int.fract (y s)| < 1 :=
      Int.abs_sub_lt_one_of_floor_eq_floor h.symm
    simpa only [Δ, mul_sub] using h'.le
  have hg (v : Fin k) : |(g v : ℝ)| ≤ (k : ℝ) := by
    have hv : (v : ℝ) ≤ k := by exact_mod_cast v.isLt.le
    have hs : (s : ℝ) ≤ k := by exact_mod_cast s.isLt.le
    simp only [g, Int.cast_sub, Int.cast_natCast]
    exact abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ v by positivity],
      by linarith [show (0 : ℝ) ≤ s by positivity]⟩
  have hterm (v w : Fin k) (h : rawTrace k q x z s = rawTrace k q x z w) :
      |(g v : ℝ)*((q : ℝ)*Δ w)| ≤ (k : ℝ) := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul (hg v) (hd w h) (abs_nonneg _) (Nat.cast_nonneg k)
  have hsmall : (q : ℝ) * |(E : ℝ)| ≤ (k : ℝ) + k := calc
    _ = |(q : ℝ)*(E : ℝ)| := by rw [abs_mul, Nat.abs_cast]
    _ = |(g u : ℝ)*((q : ℝ)*Δ t) - (g t : ℝ)*((q : ℝ)*Δ u)| := by rw [he]; congr 1; ring
    _ ≤ |(g u : ℝ)*((q : ℝ)*Δ t)| + |(g t : ℝ)*((q : ℝ)*Δ u)| := abs_sub _ _
    _ ≤ _ := add_le_add (hterm u t hst) (hterm t u hsu)
  have he0 : E = 0 := by
    by_contra hne
    have hE : 1 ≤ |(E : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hq' : 2*(k : ℝ) < q := by exact_mod_cast hq
    linarith only [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) q) hE, hsmall, hq']
  have hcol := sub_eq_zero.mp (he.symm.trans (by simp only [he0, Int.cast_zero]))
  simpa only [g, Int.cast_sub, Int.cast_natCast, Δ, y] using hcol

/-- All radix digits have the correct divided differences on any three hits
of a raw row. This physical, integer-valued conclusion is independent of the
norm and of any restriction on the size of the window. -/
theorem digi_three_point_of_rawKey_eq {m k q L R a d : ℕ} (hR : 0 < R)
    (hqL : L ∣ q) (hq : 2*k < q) {s t u : Fin k}
    (hst : @rawKey m q R (point a d s) = rawKey q R (point a d t))
    (hsu : @rawKey m q R (point a d s) = rawKey q R (point a d u)) (i : Fin m) :
    ((u : ℤ)-(s : ℤ)) * (digi L R (point a d t) i - digi L R (point a d s) i) =
      ((t : ℤ)-(s : ℤ)) * (digi L R (point a d u) i - digi L R (point a d s) i) := by
  have ht {v : Fin k} (h : @rawKey m q R (point a d s) = rawKey q R (point a d v)) (j : Fin m) :
      rawTrace k q (phases R a j) (phases R d j) s =
        rawTrace k q (phases R a j) (phases R d j) v := by
    simpa only [rawKey, phases_point, rawTrace] using congrFun h j
  have hphase (j : Fin m) : ((u : ℝ)-(s : ℝ)) * (Int.fract ((L : ℝ)*phases R (point a d t) j) -
      Int.fract ((L : ℝ)*phases R (point a d s) j)) =
      ((t : ℝ)-(s : ℝ)) * (Int.fract ((L : ℝ)*phases R (point a d u) j) -
      Int.fract ((L : ℝ)*phases R (point a d s) j)) := by
    have hq0 : 0 < q := by omega
    rw [scaled_fract_sub_of_raw_eq hq0 hqL (congrFun hst j).symm,
      scaled_fract_sub_of_raw_eq hq0 hqL (congrFun hsu j).symm]
    simp only [phases_point]
    linear_combination (L : ℝ) * rawTrace_three_point hq _ _ (ht hst j) (ht hsu j)
  exact_mod_cast digi_affine_relation hR hphase i

/-- Each natural number below `R^m` is determined by its `m` ordinary digits.
The proof peels off the least significant digit and divides by `R`. -/
private theorem row_eq_of_radix_digits {R m a b : ℕ} (hR : 0 < R)
    (ha : a < R^m) (hb : b < R^m) (h : ∀ j < m, a / (R^j) % R = b / (R^j) % R) :
    a = b := by
  induction m generalizing a b with
  | zero => simp only [pow_zero] at ha hb; omega
  | succ m ih =>
    have hmod : a % R = b % R := by simpa using h 0 (by omega)
    have hdiv : a / R = b / R := by
      refine ih ((Nat.div_lt_iff_lt_mul hR).mpr (by simpa only [pow_succ] using ha))
        ((Nat.div_lt_iff_lt_mul hR).mpr (by simpa only [pow_succ] using hb)) ?_
      intro j hj
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (j+1) (by omega)
    calc a = a % R + R*(a/R) := (Nat.mod_add_div _ _).symm
         _ = b % R + R*(b/R) := by rw [hdiv, hmod]
         _ = b := Nat.mod_add_div _ _

/-- Equality of all the scaled digits determines a physical site below the
radix capacity. There is no primality or coprimality hypothesis. -/
theorem eq_of_digi_eq {m L R n p : ℕ} (hR : 0 < R) (hL : 0 < L)
    (hn : L*n < R^m) (hp : L*p < R^m) (h : ∀ i : Fin m, digi L R n i = digi L R p i) : n = p := by
  apply Nat.mul_left_cancel hL
  apply row_eq_of_radix_digits hR hn hp
  intro j hj
  exact Int.ofNat.inj (h ⟨j, hj⟩)

/-- A straight line cannot meet a sphere at three distinct times, unless its
endpoints coincide. The identity below is strictly convex without taking any
square roots or dividing by the time gaps. -/
private theorem row_endpoints_eq_of_norm {m : ℕ} {A B : ℤ} (hA : 0 < A) (hAB : A < B)
    {x y z : Fin m → ℤ} (hcol : ∀ i, B*(y i-x i) = A*(z i-x i))
    (hxy : ∑ i, x i^2 = ∑ i, y i^2) (hxz : ∑ i, x i^2 = ∑ i, z i^2) :
    ∀ i, z i = x i := by
  have hind (i : Fin m) : A*(B-A)*(z i-x i)^2 =
      B*(B-A)*(x i)^2 + A*B*(z i)^2 - B^2*(y i)^2 := by
    have he : B*y i = (B-A)*x i + A*z i := by linarith only [hcol i]
    calc
      _ = B*(B-A)*(x i)^2 + A*B*(z i)^2 - ((B-A)*x i + A*z i)^2 := by ring
      _ = _ := by rw [← he]; ring
  have hsum : A*(B-A)*(∑ i, (z i-x i)^2) = 0 := calc
    _ = ∑ i, A*(B-A)*(z i-x i)^2 := mul_sum ..
    _ = B*(B-A)*(∑ i, x i^2) + A*B*(∑ i, z i^2) - B^2*(∑ i, y i^2) := by
      simp only [hind, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    _ = 0 := by rw [← hxy, ← hxz]; ring
  have hpos : 0 < A*(B-A) := mul_pos hA (sub_pos.mpr hAB)
  have hs := (mul_eq_zero.mp hsum).resolve_left hpos.ne'
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i-x i))).mp hs
  intro i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 i (mem_univ _)))

/-- It suffices to exclude three ordered occurrences of one address. -/
private theorem row_readTwo_of_no_triple {k : ℕ} {ι : Type*} [DecidableEq ι]
    (f : Fin k → ι) (h : ∀ s t u : Fin k, s < t → t < u → f s = f t → f s = f u → False) :
    fineReadTwo f := by
  intro j
  let F := univ.filter fun v => f v = j
  change F.card ≤ 2
  by_contra hn
  have hc : 3 ≤ F.card := by omega
  let e := F.orderEmbOfCardLe hc
  have he (v : Fin 3) : f (e v) = j := (mem_filter.mp (F.orderEmbOfCardLe_mem hc v)).2
  exact h (e 0) (e 1) (e 2) (e.strictMono (by decide : (0 : Fin 3) < 1))
    (e.strictMono (by decide : (1 : Fin 3) < 2)) ((he 0).trans (he 1).symm) ((he 0).trans (he 2).symm)

/-- On a physical nonzero-step window, a raw-grid address together with the
squared digit norm is read at most twice. If three sites shared this fine
key, all their digits would satisfy a common affine relation, and strict
convexity would force the two endpoints to be the same physical site. -/
theorem readTwo_window {m k N q L R a d : ℕ} (hR : 2 ≤ R) (hL : 0 < L)
    (hqL : L ∣ q) (hq : 4*(k+1) ≤ q) (hN : L*N < R^m) (hw : Window k N a d) :
    fineReadTwo (fun t : Fin k => @fineKey m q L R (point a d t)) := by
  apply row_readTwo_of_no_triple
  intro s t u hst htu hst' hsu'
  let n (v : Fin k) := point a d v
  have hR0 : 0 < R := by omega
  have hq' : 2*k < q := by omega
  have hsiz (v : Fin k) : L*n v < R^m := (Nat.mul_le_mul_left L (hw.2 v)).trans_lt hN
  have hrowst : @rawKey m q R (n s) = rawKey q R (n t) := congrArg Prod.fst hst'
  have hrowsu : @rawKey m q R (n s) = rawKey q R (n u) := congrArg Prod.fst hsu'
  have hns : normKey m L R (n s) = normKey m L R (n t) := congrArg Prod.snd hst'
  have hnu : normKey m L R (n s) = normKey m L R (n u) := congrArg Prod.snd hsu'
  have ht : (s : ℤ) < (t : ℤ) := by exact_mod_cast (show s.val < t.val from hst)
  have hu : (t : ℤ) < (u : ℤ) := by exact_mod_cast (show t.val < u.val from htu)
  have hend := row_endpoints_eq_of_norm (m := m) (x := digi L R (n s)) (y := digi L R (n t))
    (z := digi L R (n u)) (sub_pos.mpr ht) (sub_lt_sub_right hu (s : ℤ))
    (digi_three_point_of_rawKey_eq hR0 hqL hq' hrowst hrowsu) hns hnu
  have hsite : n u = n s := eq_of_digi_eq hR0 hL (hsiz u) (hsiz s) hend
  have hlt : n s < n u := Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_right (show s.val < u.val from hst.trans htu) hw.1) a
  exact hlt.ne hsite.symm

end
end SC138
