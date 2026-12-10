import Submission.P773NativeData

/-! # Finite folded Hilbert–Schmidt estimates for the native trilinear kernel -/
namespace P773Fold
noncomputable section
open Finset P773Native MidpointCombGram773
open scoped BigOperators ComplexConjugate

/-- Split the full grid at `j=i*L+s`, with the short offset as outer index. -/
theorem sum_grid {M : Type*} [AddCommMonoid M] (L H : ℕ) (F : ℕ → M) :
    (∑ j ∈ range (L*H), F j) = ∑ s ∈ range L, ∑ i ∈ range H, F (i*L+s) := by
  rw [sum_comm]
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih, Nat.mul_comm H L]

private abbrev join {m n : ℕ} (co : m.Coprime n) (a b : ℕ) : ℕ :=
  (Nat.chineseRemainder co a b).val

private theorem join_mod {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) (k : ℕ) :
    join co (k%m) (k%n) = k%(m*n) := by
  have h := Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq k m).symm (Nat.mod_modEq k n).symm
  exact h.symm.trans (Nat.mod_modEq k (m*n)).symm |>.eq_of_lt_of_lt
    (Nat.chineseRemainder_lt_mul co _ _ hm.ne' hn.ne') (Nat.mod_lt _ (Nat.mul_pos hm hn))

private theorem sum_crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (m*n), F (i%m) (i%n)) = ∑ a ∈ range m, ∑ b ∈ range n, F a b := by
  classical
  rw [← sum_product (range m) (range n) (fun p => F p.1 p.2)]
  apply sum_bij' (fun i _ => (i%m,i%n)) (fun p _ => join co p.1 p.2)
  · intro i _; exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), mem_range.mpr (Nat.mod_lt _ hn)⟩
  · intro p _; exact mem_range.mpr (Nat.chineseRemainder_lt_mul _ _ _ hm.ne' hn.ne')
  · intro i hi; exact (join_mod hm hn co i).trans (Nat.mod_eq_of_lt (mem_range.mp hi))
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have h := (Nat.chineseRemainder co a b).property
    exact Prod.ext (Eq.trans h.1 (Nat.mod_eq_of_lt (mem_range.mp ha)))
      (Eq.trans h.2 (Nat.mod_eq_of_lt (mem_range.mp hb)))
  · intros; rfl

private theorem sum_crt3 {q u v : ℕ} (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (qu : q.Coprime u) (qv : q.Coprime v) (uv : u.Coprime v) (T : ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ range (q*u*v), T (i%q) (i%u) (i%v)) =
      ∑ x ∈ range q, ∑ y ∈ range u, ∑ z ∈ range v, T x y z := by
  calc
    _ = ∑ i ∈ range (q*u*v), T (i%(q*u)%q) (i%(q*u)%u) (i%v) := by
      simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right q u), Nat.mod_mod_of_dvd _ (dvd_mul_left u q)]
    _ = ∑ j ∈ range (q*u), ∑ z ∈ range v, T (j%q) (j%u) z :=
      sum_crt (Nat.mul_pos hq hu) hv (qv.mul_left uv) (fun j z => T (j%q) (j%u) z)
    _ = _ := sum_crt hq hu qu (fun x y => ∑ z ∈ range v, T x y z)

private theorem sum_join {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) (F : ℕ → ℝ) :
    (∑ a ∈ range m, ∑ b ∈ range n, F (join co a b)) = ∑ i ∈ range (m*n), F i := by
  rw [← sum_crt hm hn co]; apply sum_congr rfl; intro i hi
  rw [join_mod hm hn co, Nat.mod_eq_of_lt (mem_range.mp hi)]

/-- Counting-measure triangle-graph Cauchy inequality. -/
theorem triangle_hs (q u v : ℕ) (A B C : ℕ → ℕ → ℝ) (hC : ∀ x y, 0 ≤ C x y) :
    (∑ x ∈ range q, ∑ y ∈ range u, ∑ z ∈ range v, A y z * B x z * C x y) ≤
      √(∑ y ∈ range u, ∑ z ∈ range v, A y z ^ 2) *
      √(∑ x ∈ range q, ∑ z ∈ range v, B x z ^ 2) *
      √(∑ x ∈ range q, ∑ y ∈ range u, C x y ^ 2) := by
  classical
  let SA y := ∑ z ∈ range v, A y z ^ 2
  let SB x := ∑ z ∈ range v, B x z ^ 2
  have ha y : 0 ≤ SA y := sum_nonneg fun _ _ => sq_nonneg _
  have hb x : 0 ≤ SB x := sum_nonneg fun _ _ => sq_nonneg _
  let D (p : ℕ × ℕ) := √(SA p.2) * √(SB p.1)
  let E (p : ℕ × ℕ) := C p.1 p.2
  let S := range q ×ˢ range u
  have hD : (∑ p ∈ S, D p ^ 2) = (∑ y ∈ range u, SA y)*(∑ x ∈ range q, SB x) := by
    dsimp only [D,S]; rw [sum_product]
    simp only [mul_pow, Real.sq_sqrt (ha _), Real.sq_sqrt (hb _), ←sum_mul, ←mul_sum]
  calc
    _ ≤ ∑ p ∈ S, D p * E p := by
      dsimp only [S,D,E]; rw [sum_product]
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
      rw [←sum_mul]; apply mul_le_mul_of_nonneg_right _ (hC x y)
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt S D E).trans_eq (by
      rw [hD, Real.sqrt_mul (sum_nonneg fun y _ => ha y), sum_product])

/-- CRT converts the three complementary residues to the edges of a triangle.
There is no extra modulus or normalization factor in this inequality. -/
theorem crt_hs {c : Dirs} (hc : c.Proper) (A B C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    (∑ i ∈ range c.prod, A (i%(c.u*c.v)) * B (i%(c.q*c.v)) * C (i%(c.q*c.u))) ≤
      √(∑ j ∈ range (c.u*c.v), A j ^ 2) * √(∑ j ∈ range (c.q*c.v), B j ^ 2) *
      √(∑ j ∈ range (c.q*c.u), C j ^ 2) := by
  rcases hc with ⟨hq,hu,hv,qu,qv,uv,_⟩
  let X y z := A (join uv y z)
  let Y x z := B (join qv x z)
  let Z x y := C (join qu x y)
  let T x y z := X y z * Y x z * Z x y
  calc
    _ = ∑ i ∈ range c.prod, T (i%c.q) (i%c.u) (i%c.v) := by
      simp only [T,X,Y,Z,join_mod hu hv uv,join_mod hq hv qv,join_mod hq hu qu]
    _ = _ := sum_crt3 hq hu hv qu qv uv T
    _ ≤ _ := (triangle_hs c.q c.u c.v X Y Z (fun x y => hC _)).trans_eq (by
      dsimp only [X,Y,Z]; rw [sum_join hu hv uv (fun j => A j^2),
        sum_join hq hv qv (fun j => B j^2), sum_join hq hu qu (fun j => C j^2)])

/-- Periodicity of the actual normalized ambiguity magnitude. -/
theorem av_add_int (N : ℕ) (f : ℤ → ℂ) (h k : ℤ) (t : ℝ) :
    av N f h (t+(k:ℝ)) = av N f h t := by
  unfold av amb
  congr 2
  apply sum_congr rfl; intro x _
  rw [show -(t+(k:ℝ))*(x:ℝ) = -t*x + ((-k*x:ℤ):ℝ) by push_cast; ring,
    e_add, e_int, mul_one]

theorem av_nonneg (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (z : ℝ) : 0 ≤ av N f h z := by
  unfold av; positivity

/-- Entry at one frequency of the original `sampleL N * c.prod` grid. -/
def site (N : ℕ) (c : Dirs) (r : ℕ) (f : ℤ → ℂ) (t : ℤ) (j : ℕ) :=
  av N f (r*t) ((r:ℝ)*ordinate (sampleL N*c.prod) j)

/-- `none` leaves a slot unchanged; `some b` restricts it to the sites of amplitude ≤ b. -/
def clip (cut : Option ℝ) (a : ℝ) : ℝ := match cut with
  | none => a
  | some b => if a ≤ b then a else 0

def comb (cut : Option ℝ) (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (θ : ℝ) := match cut with
  | none => mass N d f h θ
  | some b => low N d f h θ b

private theorem clip_nonneg (cut : Option ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ clip cut a := by
  cases cut with
  | none => exact ha
  | some b => dsimp [clip]; split_ifs <;> positivity

private theorem clip_energy (cut : Option ℝ) (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (θ : ℝ) :
    (∑ j ∈ range d, (clip cut (av N f h ((θ+j)/d)))^2) = comb cut N d f h θ := by
  cases cut with
  | none => rfl
  | some b =>
    apply sum_congr rfl; intro j _; dsimp [clip]; split_ifs <;> simp

/-- Exact frequency folding at a single site when `d` is the complementary product. -/
theorem site_mod (N : ℕ) (c : Dirs) {r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    (H : c.prod = r*d) (f : ℤ → ℂ) (t : ℤ) (i s : ℕ) :
    site N c r f t (i*sampleL N+s) =
    av N f (r*t) ((ordinate (sampleL N) s + (i%d:ℕ))/d) := by
  let L := sampleL N
  have hL : 0 < (L:ℝ) := by dsimp [L,sampleL]; positivity
  have hrr : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hdr : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hi : (i%d:ℕ) + (d:ℝ)*(i/d:ℕ) = (i:ℝ) := by exact_mod_cast Nat.mod_add_div i d
  change av N f (r*t) ((r:ℝ)*ordinate (L*c.prod) (i*L+s)) = _
  rw [← av_add_int N f (r*t) (i/d:ℕ) ((ordinate L s + (i%d:ℕ))/d)]
  congr 1
  unfold ordinate
  rw [H]; simp only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast]
  field_simp
  linear_combination (L:ℝ)*hi.symm

/-- The fixed-offset inequality with any combination of genuine low restrictions.
In particular the three single-slot restrictions have `low` in exactly that factor. -/
theorem row_hs {N : ℕ} {c : Dirs} (hc : c.Proper) (f g w : ℤ → ℂ) (t : ℤ)
    (s : ℕ) (a b e : Option ℝ) :
    (∑ i ∈ range c.prod,
      clip a (site N c c.q f t (i*sampleL N+s)) *
      clip b (site N c c.u g t (i*sampleL N+s)) *
      clip e (site N c c.v w t (i*sampleL N+s))) ≤
      √(comb a N (c.u*c.v) f (c.q*t) (ordinate (sampleL N) s)) *
      √(comb b N (c.q*c.v) g (c.u*t) (ordinate (sampleL N) s)) *
      √(comb e N (c.q*c.u) w (c.v*t) (ordinate (sampleL N) s)) := by
  let θ := ordinate (sampleL N) s
  let A (j : ℕ) := clip a (av N f (c.q*t) ((θ+(j:ℝ))/(c.u*c.v:ℕ)))
  let B (j : ℕ) := clip b (av N g (c.u*t) ((θ+(j:ℝ))/(c.q*c.v:ℕ)))
  let C (j : ℕ) := clip e (av N w (c.v*t) ((θ+(j:ℝ))/(c.q*c.u:ℕ)))
  have hq := hc.1; have hu := hc.2.1; have hv := hc.2.2.1
  have h := crt_hs hc A B C (fun j => clip_nonneg _ (av_nonneg ..))
  dsimp only [A,B,C] at h
  rw [clip_energy,clip_energy,clip_energy] at h
  simp_rw [site_mod N c hq (Nat.mul_pos hu hv) (by dsimp [Dirs.prod]; ring),
    site_mod N c hu (Nat.mul_pos hq hv) (by dsimp [Dirs.prod]; ring),
    site_mod N c hv (Nat.mul_pos hq hu) (by dsimp [Dirs.prod]; ring)]
  exact h

theorem mass_nonneg (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (θ : ℝ) : 0 ≤ mass N d f h θ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem low_nonneg (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (θ b : ℝ) : 0 ≤ low N d f h θ b := by
  apply sum_nonneg; intro j _; split_ifs <;> positivity

private theorem orth_dvd {d : ℕ} (hd : 0 < d) (k : ℤ) :
    (∑ j ∈ range d, e ((j:ℝ)/d*(k:ℝ))) = if (d:ℤ) ∣ k then (d:ℂ) else 0 := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have hd'' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hk : ((k%(d:ℤ):ℤ):ℝ) + (d:ℝ)*((k/(d:ℤ):ℤ):ℝ) = k := by
    exact_mod_cast Int.emod_add_mul_ediv k d
  have he (j : ℕ) : e ((j:ℝ)/d*(k:ℝ)) = e ((j:ℝ)/d*((k%d:ℤ):ℝ)) := by
    rw [show (j:ℝ)/d*(k:ℝ) = (j:ℝ)/d*((k%d:ℤ):ℝ) + (((j:ℤ)*(k/d):ℤ):ℝ) by
      simp only [Int.cast_mul,Int.cast_natCast]; field_simp; linear_combination (j:ℝ)*hk.symm,
      e_add, e_int, mul_one]
  simp_rw [he]
  rw [geom_orth d _ (by rw [abs_of_nonneg (Int.emod_nonneg _ hd'.ne')]; exact Int.emod_lt_of_pos _ hd')]
  simp only [Int.dvd_iff_emod_eq_zero]

/-- Exact Fourier projection onto the modes divisible by `d`, with the genuine
horizontal ambiguity coefficients (valid also for an off-grid translate). -/
theorem mass_spectral {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (f : ℤ → ℂ) (hf : slot N f)
    (h : ℤ) (θ : ℝ) :
    ((mass N d f h θ * (N:ℝ)^2 : ℝ) : ℂ) =
    (d:ℂ) * ∑ k ∈ (box (2*N)).filter (fun k => (d:ℤ) ∣ k), hess N f h k * e (-(θ/d)*(k:ℝ)) := by
  classical
  have hNr : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he (j : ℕ) :
      ((av N f h ((θ+j)/d)^2 * (N:ℝ)^2 : ℝ):ℂ) =
      ∑ k ∈ box (2*N), (hess N f h k * e (-(θ/d)*(k:ℝ))) * e ((j:ℝ)/d*((-k:ℤ):ℝ)) := by
    unfold av
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hNr), ←Complex.normSq_eq_norm_sq, amb_power N f hf.2]
    apply sum_congr rfl; intro k _
    rw [mul_assoc, ←e_add]; congr 2; push_cast; ring
  unfold mass
  rw [sum_mul, Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm, mul_sum, sum_filter]
  apply sum_congr rfl; intro k _
  rw [←mul_sum, orth_dvd hd]; simp only [dvd_neg]
  split_ifs <;> ring

private theorem box_card (N : ℕ) : (box N).card = 2*N+1 := by
  unfold MidpointCombGram773.box; rw [Int.card_Icc]; omega

private theorem hess_bound {N : ℕ} (hN : 0 < N) (f : ℤ → ℂ) (hf : slot N f) (h k : ℤ) :
    ‖hess N f h k‖ ≤ 3*(N:ℝ) := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _x ∈ box N, (1:ℝ) := by
      apply sum_le_sum; intro x _
      simp only [rect, norm_mul, Complex.norm_conj]
      calc
        _ ≤ (1:ℝ)*1*(1*1) := by gcongr <;> exact hf.1 _
        _ = 1 := by norm_num
    _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, mul_one, box_card]; push_cast
                have : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith

/-- The count of divisible modes including both signs and zero. -/
private theorem count_modes (N d : ℕ) (hd : 0 < d) :
    ((box (2*N)).filter (fun k => (d:ℤ) ∣ k)).card * d ≤ 4*N+d := by
  let S := (box (2*N)).filter (fun k => (d:ℤ) ∣ k)
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have ht : S.card ≤ (box (2*N/d)).card := by
    apply card_le_card_of_injOn (fun k : ℤ => k/(d:ℤ))
    · intro k hk
      obtain ⟨hk,⟨l,rfl⟩⟩ := mem_filter.mp hk
      change (d:ℤ)*l/(d:ℤ) ∈ box (2*N/d)
      rw [Int.mul_ediv_cancel_left _ hd'.ne']
      obtain ⟨hl,hr⟩ := mem_Icc.mp hk
      apply mem_Icc.mpr
      rw [Int.natCast_ediv]
      constructor
      · rw [neg_le, Int.le_ediv_iff_mul_le hd']; linarith
      · rw [Int.le_ediv_iff_mul_le hd']; linarith
    · intro k hk j hj he
      obtain ⟨_,⟨l,rfl⟩⟩ := mem_filter.mp hk
      obtain ⟨_,⟨m,rfl⟩⟩ := mem_filter.mp hj
      simpa only [Int.mul_ediv_cancel_left _ hd'.ne'] using congrArg (fun z : ℤ => (d:ℤ)*z) he
  rw [box_card] at ht
  calc
    _ ≤ (2*(2*N/d)+1)*d := Nat.mul_le_mul_right _ ht
    _ = 2*((2*N/d)*d)+d := by ring
    _ ≤ _ := by have hh := Nat.div_mul_le_self (2*N) d; omega

private theorem mass_times_sq_le {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (f : ℤ → ℂ) (hf : slot N f)
    (h : ℤ) (θ : ℝ) :
    mass N d f h θ * (N:ℝ)^2 ≤
      (((box (2*N)).filter (fun k => (d:ℤ) ∣ k)).card : ℝ)*d*(3*N) := by
  have he := congrArg norm (mass_spectral hN hd f hf h θ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mass_nonneg ..) (sq_nonneg _)),
    norm_mul, Complex.norm_natCast] at he
  rw [he]
  calc
    _ ≤ (d:ℝ)* ∑ k ∈ (box (2*N)).filter (fun k => (d:ℤ) ∣ k), ‖hess N f h k * e (-(θ/d)*(k:ℝ))‖ := by
      gcongr; exact norm_sum_le ..
    _ ≤ (d:ℝ)* ∑ _k ∈ (box (2*N)).filter (fun k => (d:ℤ) ∣ k), 3*(N:ℝ) := by
      gcongr with k hk
      rw [norm_mul, show ‖e (-(θ/d)*(k:ℝ))‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
      exact hess_bound hN f hf h k
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Uniform bound at every real offset, including the long-comb correction. -/
theorem mass_le {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (θ : ℝ) :
    mass N d f h θ ≤ 3*(4+(d:ℝ)/N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hn)).mp
  apply (mass_times_sq_le hN hd f hf h θ).trans
  calc
    _ ≤ (4*(N:ℝ)+d)*(3*N) := by gcongr; exact_mod_cast count_modes N d hd
    _ = _ := by field_simp

/-- In the short-height regime there is no loss in the comb length. -/
theorem mass_short {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (hdN : d ≤ N)
    (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (θ : ℝ) : mass N d f h θ ≤ 15 := by
  apply (mass_le hN hd f hf h θ).trans
  have hd' : (d:ℝ)/N ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hdN)
  linarith

/-- Reading a comb at all short offsets recovers the full finer grid exactly. -/
theorem sum_mass_grid (N : ℕ) {L d : ℕ} (hL : 0 < L) (hd : 0 < d)
    (f : ℤ → ℂ) (h : ℤ) :
    (∑ s ∈ range L, mass N d f h (ordinate L s)) = mass N (L*d) f h 0 := by
  unfold mass; rw [sum_grid L d]
  apply sum_congr rfl; intro s _; apply sum_congr rfl; intro i _
  congr 2
  unfold ordinate; push_cast; field_simp; ring

private theorem singleton_modes {N D : ℕ} (hD : 2*N < D) :
    (box (2*N)).filter (fun k => (D:ℤ) ∣ k) = {0} := by
  ext k
  simp only [mem_filter,MidpointCombGram773.box,mem_Icc,mem_singleton]
  constructor
  · rintro ⟨⟨hl,hr⟩,hk⟩; by_contra hn
    have hi := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hk)
    have h' : (2*N:ℕ) < (D:ℤ) := by exact_mod_cast hD
    have ha := abs_le.mpr (And.intro hl hr); omega
  · rintro rfl; simp

/-- Exact full discrete Parseval, still with the native `1/N` normalization. -/
theorem full_parseval {N D : ℕ} (hN : 0 < N) (hD : 2*N < D)
    (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) :
    mass N D f h 0 * (N:ℝ)^2 = (D:ℝ) * ∑ x ∈ box N, ‖f (x+h)‖^2 * ‖f x‖^2 := by
  have he := mass_spectral hN (by omega : 0 < D) f hf h 0
  rw [singleton_modes hD, sum_singleton, Int.cast_zero, mul_zero, e_zero, mul_one] at he
  have hh : hess N f h 0 = ((∑ x ∈ box N, ‖f (x+h)‖^2 * ‖f x‖^2 : ℝ):ℂ) := by
    simp only [hess,rect,add_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,mul_pow,
      Complex.ofReal_sum]
  rw [hh, ←Complex.ofReal_natCast, ←Complex.ofReal_mul] at he
  exact Complex.ofReal_injective he

/-- Integrated mass for every positive `d`, not just `d ≤ N`. -/
theorem sum_mass_le {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) :
    (∑ s ∈ range (sampleL N), mass N d f h (ordinate (sampleL N) s)) ≤
      3*(sampleL N:ℝ)*d/N := by
  have hL : 2*N < sampleL N := by unfold sampleL; omega
  have hD : 2*N < sampleL N*d := hL.trans_le (Nat.le_mul_of_pos_right _ hd)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [sum_mass_grid N (by omega) hd]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hn)).mp
  rw [full_parseval hN hD f hf h]
  have hb : (∑ x ∈ box N, ‖f (x+h)‖^2 * ‖f x‖^2) ≤ 3*(N:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ box N, (1:ℝ)^2*1^2 := by
        apply sum_le_sum; intro x _; gcongr <;> exact hf.1 _
      _ ≤ _ := by simp only [one_pow,mul_one,sum_const,nsmul_eq_mul,box_card]; push_cast
                  have : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
  calc
    _ ≤ ((sampleL N*d:ℕ):ℝ)*(3*N) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by push_cast; field_simp

/-- Native normalization, with the full (not the folded) grid size. -/
def pref (N : ℕ) (c : Dirs) : ℝ := (c.q:ℝ)^2 / (sampleL N*c.prod : ℕ)

/-- Worst reciprocal leg ratio, in the reals. -/
def aspect (c : Dirs) : ℝ := max ((c.q:ℝ)/c.u) ((c.q:ℝ)/c.v)

/-- Independent optional masks on the literal native sites. -/
def triCut (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (t : ℤ) (a b e : Option ℝ) : ℝ :=
  pref N c * ∑ j ∈ range (sampleL N*c.prod),
    clip a (site N c c.q f t j) * clip b (site N c c.u g t j) * clip e (site N c c.v w t j)

@[simp] theorem triCut_none (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (t : ℤ) :
    triCut N c f g w t none none none = trilinear N c f g w t := rfl

private theorem pref_nonneg (N : ℕ) (c : Dirs) : 0 ≤ pref N c := by unfold pref; positivity

/-- The folded HS bound, before estimating the offset sum. -/
theorem folded_hs {N : ℕ} {c : Dirs} (hc : c.Proper) (f g w : ℤ → ℂ) (t : ℤ)
    (a b e : Option ℝ) :
    triCut N c f g w t a b e ≤ pref N c * ∑ s ∈ range (sampleL N),
      √(comb a N (c.u*c.v) f (c.q*t) (ordinate (sampleL N) s)) *
      √(comb b N (c.q*c.v) g (c.u*t) (ordinate (sampleL N) s)) *
      √(comb e N (c.q*c.u) w (c.v*t) (ordinate (sampleL N) s)) := by
  unfold triCut; rw [sum_grid]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => row_hs hc f g w t s a b e) (pref_nonneg ..)

private theorem one_le_aspect {c : Dirs} (hc : c.Proper) : 1 ≤ aspect c := by
  apply le_trans _ (le_max_left _ _)
  apply (one_le_div₀ (by exact_mod_cast hc.2.1)).mpr
  exact_mod_cast (show c.u ≤ c.q by nlinarith [hc.2.2.2.2.2.2])

private abbrev rate (N : ℕ) (c : Dirs) : ℝ := 3*((c.q:ℝ)/N)*aspect c

private theorem scaled_mass {N r d : ℕ} {c : Dirs} (hN : 0 < N) (hr : 0 < r) (hd : 0 < d)
    (hH : c.prod = r*d) (hratio : (c.q:ℝ)/r ≤ aspect c) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) :
    pref N c * (∑ s ∈ range (sampleL N), mass N d f h (ordinate (sampleL N) s)) ≤ rate N c := by
  calc
    _ ≤ pref N c * (3*(sampleL N:ℝ)*d/N) :=
      mul_le_mul_of_nonneg_left (sum_mass_le hN hd f hf h) (pref_nonneg ..)
    _ = 3*((c.q:ℝ)/N)*((c.q:ℝ)/r) := by
      have hL : 0 < (sampleL N:ℝ) := by unfold sampleL; positivity
      unfold pref; rw [hH]; push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

private theorem scaled_masses {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w) (t : ℤ) :
    pref N c * (∑ s ∈ range (sampleL N), mass N (c.u*c.v) f (c.q*t) (ordinate (sampleL N) s)) ≤ rate N c ∧
    pref N c * (∑ s ∈ range (sampleL N), mass N (c.q*c.v) g (c.u*t) (ordinate (sampleL N) s)) ≤ rate N c ∧
    pref N c * (∑ s ∈ range (sampleL N), mass N (c.q*c.u) w (c.v*t) (ordinate (sampleL N) s)) ≤ rate N c := by
  have hq := hc.1; have hu := hc.2.1; have hv := hc.2.2.1
  refine ⟨scaled_mass hN hq (Nat.mul_pos hu hv) (by unfold Dirs.prod; ring) ?_ f hf _,
    scaled_mass hN hu (Nat.mul_pos hq hv) (by unfold Dirs.prod; ring) (le_max_left _ _) g hg _,
    scaled_mass hN hv (Nat.mul_pos hq hu) (by unfold Dirs.prod; ring) (le_max_right _ _) w hw _⟩
  simpa [div_self (Nat.cast_ne_zero.mpr hq.ne' : (c.q:ℝ) ≠ 0)] using one_le_aspect hc

/-- Remove one bounded square-root factor and integrate the other two by Cauchy. -/
private theorem sum_extract (S : Finset ℕ) (P Q W : ℕ → ℝ) {a B T : ℝ} (ha : 0 ≤ a)
    (hW : ∀ s ∈ S, W s ≤ B) (hP : ∀ s, 0 ≤ P s) (hQ : ∀ s, 0 ≤ Q s)
    (p : a*(∑ s ∈ S, P s) ≤ T) (q : a*(∑ s ∈ S, Q s) ≤ T) :
    a*(∑ s ∈ S, √(W s)*√(P s)*√(Q s)) ≤ T*√B := by
  have hh : (∑ s ∈ S, 2*(√(P s)*√(Q s))) ≤ ∑ s ∈ S, (P s+Q s) := by
    apply sum_le_sum; intro s _
    nlinarith [sq_nonneg (√(P s)-√(Q s)), Real.sq_sqrt (hP s), Real.sq_sqrt (hQ s)]
  rw [←mul_sum, sum_add_distrib] at hh
  have hi : a*(∑ s ∈ S, √(P s)*√(Q s)) ≤ T := by
    linarith only [mul_le_mul_of_nonneg_left hh ha, p, q]
  calc
    _ ≤ a*(∑ s ∈ S, √B*(√(P s)*√(Q s))) := by
      apply mul_le_mul_of_nonneg_left _ ha
      apply sum_le_sum; intro s hs; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hW s hs)) (by positivity)
    _ = (a*(∑ s ∈ S, √(P s)*√(Q s)))*√B := by rw [←mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)

/-- Uniform mass budget in the first slot at the **actual** folded offsets. -/
theorem triCut_first {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w) (t : ℤ) (a : Option ℝ) {B : ℝ}
    (hB : ∀ s ∈ range (sampleL N), comb a N (c.u*c.v) f (c.q*t) (ordinate (sampleL N) s) ≤ B) :
    triCut N c f g w t a none none ≤ 3*((c.q:ℝ)/N)*aspect c*√B := by
  apply (folded_hs hc f g w t a none none).trans
  obtain ⟨_,p,q⟩ := scaled_masses hN hc f g w hf hg hw t
  exact sum_extract _ _ _ _ (pref_nonneg ..) hB (fun _ => mass_nonneg ..) (fun _ => mass_nonneg ..) p q

/-- Uniform mass budget in the middle slot; the other two masses use only Parseval. -/
theorem triCut_middle {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w) (t : ℤ) (a : Option ℝ) {B : ℝ}
    (hB : ∀ s ∈ range (sampleL N), comb a N (c.q*c.v) g (c.u*t) (ordinate (sampleL N) s) ≤ B) :
    triCut N c f g w t none a none ≤ 3*((c.q:ℝ)/N)*aspect c*√B := by
  apply (folded_hs hc f g w t none a none).trans
  obtain ⟨p,_,q⟩ := scaled_masses hN hc f g w hf hg hw t
  simpa only [comb, mul_comm, mul_left_comm, mul_assoc] using
    (sum_extract _ _ _ _ (pref_nonneg ..) hB (fun _ => mass_nonneg ..) (fun _ => mass_nonneg ..) p q)

/-- Uniform mass budget in the last slot. -/
theorem triCut_last {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w) (t : ℤ) (a : Option ℝ) {B : ℝ}
    (hB : ∀ s ∈ range (sampleL N), comb a N (c.q*c.u) w (c.v*t) (ordinate (sampleL N) s) ≤ B) :
    triCut N c f g w t none none a ≤ 3*((c.q:ℝ)/N)*aspect c*√B := by
  apply (folded_hs hc f g w t none none a).trans
  obtain ⟨p,q,_⟩ := scaled_masses hN hc f g w hf hg hw t
  simpa only [comb, mul_comm, mul_left_comm, mul_assoc] using
    (sum_extract _ _ _ _ (pref_nonneg ..) hB (fun _ => mass_nonneg ..) (fun _ => mass_nonneg ..) p q)

private theorem samples_ne (N : ℕ) : (range (sampleL N)).Nonempty :=
  ⟨0,mem_range.mpr (by unfold sampleL; omega)⟩

/-- Finite maximum over the sampled offsets. Different slots need not maximize at the same `s`. -/
def supLow (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (b : ℝ) : ℝ :=
  (range (sampleL N)).sup' (samples_ne N) (fun s => low N d f h (ordinate (sampleL N) s) b)

theorem low_le_supLow (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (b : ℝ) {s : ℕ} (hs : s ∈ range (sampleL N)) :
    low N d f h (ordinate (sampleL N) s) b ≤ supLow N d f h b :=
  le_sup' (fun s => low N d f h (ordinate (sampleL N) s) b) hs

theorem supLow_attained (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (b : ℝ) :
    ∃ s ∈ range (sampleL N), supLow N d f h b = low N d f h (ordinate (sampleL N) s) b :=
  exists_mem_eq_sup' (samples_ne N) _

theorem supLow_le_iff (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (b B : ℝ) :
    supLow N d f h b ≤ B ↔ ∀ s ∈ range (sampleL N), low N d f h (ordinate (sampleL N) s) b ≤ B :=
  sup'_le_iff (samples_ne N) _

/-- A *single* native site at which all three slots exceed `b`. -/
def HighSite (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (t : ℤ) (b : ℝ) : Prop :=
  ∃ j ∈ range (sampleL N*c.prod), b < site N c c.q f t j ∧ b < site N c c.u g t j ∧ b < site N c c.v w t j

/-- Compatible peaks have one common offset AND one common CRT residue. -/
theorem highSite_iff_folded (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (t : ℤ) (b : ℝ) :
    HighSite N c f g w t b ↔ ∃ s ∈ range (sampleL N), ∃ i ∈ range c.prod,
      b < site N c c.q f t (i*sampleL N+s) ∧ b < site N c c.u g t (i*sampleL N+s) ∧
      b < site N c c.v w t (i*sampleL N+s) := by
  let L := sampleL N
  have hL : 0 < L := by unfold L sampleL; omega
  constructor
  · rintro ⟨j,hj,hj'⟩
    have hi : j/L < c.prod := (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [L,Nat.mul_comm] using mem_range.mp hj)
    refine ⟨j%L,mem_range.mpr (Nat.mod_lt _ hL),j/L,mem_range.mpr hi,?_⟩
    have hrep : j/L*L+j%L = j := by rw [Nat.mul_comm (j/L) L, Nat.div_add_mod]
    simpa only [←show L = sampleL N from rfl,hrep] using hj'
  · rintro ⟨s,hs,i,hi,h⟩
    refine ⟨i*L+s,mem_range.mpr ?_,h⟩
    have hs' : s < L := mem_range.mp hs
    have hh := Nat.mul_le_mul_right L (mem_range.mp hi : i+1 ≤ c.prod)
    rw [Nat.succ_mul] at hh
    change i*L+s < L*c.prod
    rw [Nat.mul_comm L c.prod]; omega

private theorem clip_cover {x y z b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : ¬(b < x ∧ b < y ∧ b < z)) :
    x*y*z ≤ clip (some b) x*y*z + x*clip (some b) y*z + x*y*clip (some b) z := by
  have hp := mul_nonneg (mul_nonneg hx hy) hz
  by_cases h : x ≤ b <;> by_cases k : y ≤ b <;> by_cases l : z ≤ b <;>
    simp [clip,h,k,l,lt_of_not_ge] at * <;> linarith

/-- This union bound is on native compatible sites, not independent lists of slot sites. -/
theorem noHigh_cover {N : ℕ} {c : Dirs} (f g w : ℤ → ℂ) (t : ℤ) (b : ℝ)
    (hno : ¬HighSite N c f g w t b) :
    trilinear N c f g w t ≤ triCut N c f g w t (some b) none none +
      triCut N c f g w t none (some b) none + triCut N c f g w t none none (some b) := by
  change pref N c * _ ≤ _
  unfold triCut; rw [←mul_add,←mul_add,←sum_add_distrib,←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (pref_nonneg ..)
  apply sum_le_sum; intro j hj
  exact clip_cover (av_nonneg ..) (av_nonneg ..) (av_nonneg ..) (fun h => hno ⟨j,hj,h⟩)

/-- Record estimate with **arbitrary** valid low-mass budgets; usable directly with
bounds uniform over real offsets or with independently chosen sample maxima. -/
theorem tri_no_high_of_bounds {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w) (t : ℤ) (b : ℝ)
    (hno : ¬HighSite N c f g w t b) {X Y Z : ℝ}
    (hx : ∀ s ∈ range (sampleL N), low N (c.u*c.v) f (c.q*t) (ordinate (sampleL N) s) b ≤ X)
    (hy : ∀ s ∈ range (sampleL N), low N (c.q*c.v) g (c.u*t) (ordinate (sampleL N) s) b ≤ Y)
    (hz : ∀ s ∈ range (sampleL N), low N (c.q*c.u) w (c.v*t) (ordinate (sampleL N) s) b ≤ Z) :
    trilinear N c f g w t ≤ 3*((c.q:ℝ)/N)*aspect c*(√X+√Y+√Z) := by
  apply (noHigh_cover f g w t b hno).trans
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (triCut_first hN hc f g w hf hg hw t (some b) hx)
    (triCut_middle hN hc f g w hf hg hw t (some b) hy)) (triCut_last hN hc f g w hf hg hw t (some b) hz)

/-- No simultaneous high site at a record forces the actual native trilinear to be
small, up to one square root of a genuine low-mass maximum per slot. -/
theorem tri_no_high {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w) (t : ℤ) (b : ℝ)
    (hno : ¬HighSite N c f g w t b) :
    trilinear N c f g w t ≤ 3*((c.q:ℝ)/N)*aspect c *
      (√(supLow N (c.u*c.v) f (c.q*t) b) + √(supLow N (c.q*c.v) g (c.u*t) b) +
        √(supLow N (c.q*c.u) w (c.v*t) b)) :=
  tri_no_high_of_bounds hN hc f g w hf hg hw t b hno (fun _ hs => low_le_supLow _ _ _ _ _ hs)
    (fun _ hs => low_le_supLow _ _ _ _ _ hs) (fun _ hs => low_le_supLow _ _ _ _ _ hs)

/-- Arbitrary-record bound without a common peak assumption or a height restriction. -/
theorem tri_crude_general {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w) (t : ℤ) :
    trilinear N c f g w t ≤ 3*((c.q:ℝ)/N)*aspect c * √(3*(4+((c.u*c.v:ℕ):ℝ)/N)) :=
  triCut_first hN hc f g w hf hg hw t none (fun _ _ => mass_le hN (Nat.mul_pos hc.2.1 hc.2.2.1) f hf _ _)

/-- In particular at short heights every record costs at most `12*(q/N)*R`.
Only the first complementary product needs the short-comb hypothesis. -/
theorem tri_crude {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper) (hshort : c.u*c.v ≤ N)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w) (t : ℤ) :
    trilinear N c f g w t ≤ 12*((c.q:ℝ)/N)*aspect c := by
  have hh := triCut_first hN hc f g w hf hg hw t none (B:=15)
    (fun _ _ => mass_short hN (Nat.mul_pos hc.2.1 hc.2.2.1) hshort f hf _ _)
  apply hh.trans
  have hr : 0 ≤ aspect c := zero_le_one.trans (one_le_aspect hc)
  have hs : √(15:ℝ) ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]
  calc
    _ ≤ 3*((c.q:ℝ)/N)*aspect c*4 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end
end P773Fold
