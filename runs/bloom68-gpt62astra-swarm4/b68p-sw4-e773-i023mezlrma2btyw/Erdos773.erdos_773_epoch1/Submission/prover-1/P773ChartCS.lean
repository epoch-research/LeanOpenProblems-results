import Submission.P773NativeData

/-! # Native chart Cauchy–Schwarz and sampled Fourier bound

We remove the second input coordinate by Cauchy–Schwarz *before* differencing.
The resulting integer plane carries no residual congruence or interval mask.
-/
namespace P773ChartCS
noncomputable section
open Finset P773Native MidpointCombGram773
open scoped BigOperators ComplexConjugate

/-- Coordinates `(x,z,s)` after removing the nuisance slot. -/
abbrev Point := ℤ × ℤ × ℤ

def On (c : Dirs) (p : Point) : Prop := (c.q:ℤ)*p.1 = c.u*p.2.1-c.v*p.2.2
instance (c : Dirs) (p : Point) : Decidable (On c p) := inferInstanceAs (Decidable (_ = _))

def plane (N : ℕ) (c : Dirs) : Finset Point :=
  ((box N) ×ˢ ((box N) ×ˢ (box N))).filter (On c)

def height (c : Dirs) (p : Point) : ℤ := (c.v*p.2.1 + c.u*p.2.2)/(c.q:ℤ)

def move (c : Dirs) (t : ℤ) (p : Point) : Point :=
  (p.1+c.q*t,p.2.1+c.u*t,p.2.2+(-(c.v:ℤ)*t))

def weight (f g w : ℤ → ℂ) (p : Point) : ℂ := f p.1 * conj (g p.2.1*w p.2.2)

/-- Unnormalized, signed post-Cauchy record; the entire plane is summed. -/
def record (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (t : ℤ) : ℂ :=
  ∑ p ∈ plane N c, weight f g w (move c t p) * conj (weight f g w p)

private theorem mem_plane {N c p} : p ∈ plane N c ↔
    p.1 ∈ box N ∧ p.2.1 ∈ box N ∧ p.2.2 ∈ box N ∧ On c p := by
  simp [plane, and_assoc]

private theorem mem_sol {N c} {x y z s : ℤ} : ((x,y),(z,s)) ∈ solutions N c ↔
    x ∈ box N ∧ y ∈ box N ∧ z ∈ box N ∧ s ∈ box N ∧
    (c.q:ℤ)*z = c.u*x+c.v*y ∧ (c.q:ℤ)*s = -(c.v:ℤ)*x+c.u*y := by
  simp [solutions, and_assoc]

private theorem qnz {c : Dirs} (hc : c.Proper) : (c.q:ℤ) ≠ 0 := by exact_mod_cast hc.1.ne'
private theorem pyth {c : Dirs} (hc : c.Proper) : (c.u:ℤ)^2+(c.v:ℤ)^2=(c.q:ℤ)^2 := by
  exact_mod_cast hc.2.2.2.2.2.2

/-- The inverse coordinate exists integrally on the *whole* plane. -/
theorem height_eq {c : Dirs} (hc : c.Proper) {p : Point} (hp : On c p) :
    (c.q:ℤ)*height c p = c.v*p.2.1+c.u*p.2.2 := by
  have co := hc.2.2.2.1.isCoprime
  have hd : (c.q:ℤ) ∣ c.v*p.2.1+c.u*p.2.2 := by
    apply co.dvd_of_dvd_mul_left
    refine ⟨(c.v:ℤ)*p.1+c.q*p.2.2,?_⟩
    unfold On at hp
    linear_combination -(c.v:ℤ)*hp + p.2.2 * pyth hc
  rw [height, mul_comm, Int.ediv_mul_cancel hd]

private theorem forward {c : Dirs} (hc : c.Proper) {p : Point} (hp : On c p) :
    (c.q:ℤ)*p.2.1 = c.u*p.1+c.v*height c p ∧
    (c.q:ℤ)*p.2.2 = -(c.v:ℤ)*p.1+c.u*height c p := by
  have hh := height_eq hc hp
  unfold On at hp
  constructor <;> apply mul_left_cancel₀ (qnz hc)
  · linear_combination -(c.u:ℤ)*hp - (c.v:ℤ)*hh - p.2.1 * pyth hc
  · linear_combination (c.v:ℤ)*hp - (c.u:ℤ)*hh - p.2.2 * pyth hc

private theorem inverse {c : Dirs} (hc : c.Proper) {x y z s : ℤ}
    (hz : (c.q:ℤ)*z=c.u*x+c.v*y) (hs : (c.q:ℤ)*s= -(c.v:ℤ)*x+c.u*y) :
    On c (x,z,s) ∧ height c (x,z,s)=y := by
  have hp : On c (x,z,s) := by
    change (c.q:ℤ)*x=c.u*z-c.v*s
    apply mul_left_cancel₀ (qnz hc)
    linear_combination -(c.u:ℤ)*hz + (c.v:ℤ)*hs - x * pyth hc
  refine ⟨hp,?_⟩
  apply mul_left_cancel₀ (qnz hc)
  rw [height_eq hc hp]
  dsimp
  apply mul_left_cancel₀ (qnz hc)
  linear_combination (c.v:ℤ)*hz + (c.u:ℤ)*hs + y * pyth hc

private theorem legs_le {c : Dirs} (hc : c.Proper) : (c.u:ℤ) ≤ c.q ∧ (c.v:ℤ) ≤ c.q := by
  have h := pyth hc
  constructor <;> nlinarith only [h, sq_nonneg (c.u:ℤ), sq_nonneg (c.v:ℤ),
    Nat.cast_nonneg (α:=ℤ) c.q, Nat.cast_nonneg (α:=ℤ) c.u, Nat.cast_nonneg (α:=ℤ) c.v]

/-- In particular the enlarged nuisance-coordinate contour is finite and exact. -/
theorem height_mem {N c} (hc : c.Proper) {p : Point} (hp : p ∈ plane N c) :
    height c p ∈ box (2*N) := by
  obtain ⟨_,hz,hs,ho⟩ := mem_plane.mp hp
  have hh := height_eq hc ho
  have hq : (0:ℤ) < c.q := by exact_mod_cast hc.1
  have hz' := mem_Icc.mp hz; have hs' := mem_Icc.mp hs
  have hu := (legs_le hc).1; have hv := (legs_le hc).2
  have hUV : (c.v:ℤ)*N+c.u*N ≤ c.q*(2*N:ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℤ) N),
               mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℤ) N)]
  apply mem_Icc.mpr
  push_cast
  constructor <;> apply (mul_le_mul_iff_right₀ hq).mp <;> rw [hh]
  · nlinarith [mul_le_mul_of_nonneg_left hz'.1 (Nat.cast_nonneg (α:=ℤ) c.v),
               mul_le_mul_of_nonneg_left hs'.1 (Nat.cast_nonneg (α:=ℤ) c.u)]
  · nlinarith [mul_le_mul_of_nonneg_left hz'.2 (Nat.cast_nonneg (α:=ℤ) c.v),
               mul_le_mul_of_nonneg_left hs'.2 (Nat.cast_nonneg (α:=ℤ) c.u)]

private theorem on_move {c p} (hc : c.Proper) (hp : On c p) (t : ℤ) : On c (move c t p) := by
  unfold On at hp ⊢; dsimp [move]
  linear_combination hp - t * pyth hc

private theorem height_move (c : Dirs) (p : Point) (t : ℤ) : height c (move c t p) = height c p := by
  unfold height move; dsimp; congr 1; ring

private theorem time_mem {N : ℕ} {c : Dirs} (hc : c.Proper) {x t : ℤ} (hx : x ∈ box N)
    (ht : x+(c.q:ℤ)*t ∈ box N) : t ∈ box (2*N/c.q) := by
  have hp : (0:ℤ) < c.q := by exact_mod_cast hc.1
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  obtain ⟨hl',hr'⟩ := mem_Icc.mp ht
  apply mem_Icc.mpr
  rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · rw [neg_le, Int.le_ediv_iff_mul_le hp]; linarith
  · rw [Int.le_ediv_iff_mul_le hp]; linarith

/-- Two integral plane points at equal height differ by exactly one lattice shift. -/
theorem same_height {c : Dirs} (hc : c.Proper) {p b : Point} (hp : On c p) (hb : On c b)
    (he : height c b = height c p) : move c ((b.1-p.1)/(c.q:ℤ)) p = b := by
  obtain ⟨hpz,hps⟩ := forward hc hp
  obtain ⟨hbz,hbs⟩ := forward hc hb
  rw [he] at hbz hbs
  have hd : (c.q:ℤ) ∣ b.1-p.1 := by
    apply hc.2.2.2.1.isCoprime.dvd_of_dvd_mul_left
    exact ⟨b.2.1-p.2.1,by linear_combination hpz-hbz⟩
  obtain ⟨t,ht⟩ := hd
  rw [ht, Int.mul_ediv_cancel_left _ (qnz hc)]
  apply Prod.ext
  · change p.1+c.q*t=b.1; linarith
  apply Prod.ext
  · change p.2.1+c.u*t=b.2.1
    apply mul_left_cancel₀ (qnz hc)
    linear_combination hpz-hbz-(c.u:ℤ)*ht
  · change p.2.2+(-(c.v:ℤ)*t)=b.2.2
    apply mul_left_cancel₀ (qnz hc)
    linear_combination hps-hbs+(c.v:ℤ)*ht

private theorem chart_plane {N c} (hc : c.Proper) (f a g w : ℤ → ℂ) (ha : slot N a) :
    chart N c f a g w = ((c.q:ℂ)/N^2) *
      ∑ p ∈ plane N c, weight f g w p * a (height c p) := by
  classical
  unfold chart; congr 1
  calc
    _ = ∑ p ∈ (plane N c).filter (fun p => height c p ∈ box N), weight f g w p * a (height c p) := by
      apply sum_nbij' (fun k : (ℤ × ℤ) × ℤ × ℤ => (k.1.1,k.2.1,k.2.2))
        (fun p : Point => ((p.1,height c p),(p.2.1,p.2.2)))
      · rintro ⟨⟨x,y⟩,z,s⟩ h
        obtain ⟨hx,hy,hz,hs,hu,hv⟩ := mem_sol.mp h
        obtain ⟨hp,he⟩ := inverse hc hu hv
        exact mem_filter.mpr ⟨mem_plane.mpr ⟨hx,hz,hs,hp⟩,he.symm ▸ hy⟩
      · rintro ⟨x,z,s⟩ h
        obtain ⟨hp,hy⟩ := mem_filter.mp h
        obtain ⟨hx,hz,hs,ho⟩ := mem_plane.mp hp
        exact mem_sol.mpr ⟨hx,hy,hz,hs,forward hc ho⟩
      · rintro ⟨⟨x,y⟩,z,s⟩ h
        obtain ⟨_,_,_,_,hu,hv⟩ := mem_sol.mp h
        simp [(inverse hc hu hv).2]
      · intros; rfl
      · rintro ⟨⟨x,y⟩,z,s⟩ h
        obtain ⟨_,_,_,_,hu,hv⟩ := mem_sol.mp h
        simp only [weight,(inverse hc hu hv).2]; ring
    _ = _ := by
      apply sum_subset (filter_subset ..)
      intro p hp hn
      have he : height c p ∉ box N := fun hy => hn (mem_filter.mpr ⟨hp,hy⟩)
      rw [ha.2 _ he,mul_zero]

/-- Unweighted (by `a`) Cauchy fiber. -/
def slice (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (y : ℤ) : ℂ :=
  ∑ p ∈ (plane N c).filter (fun p => height c p = y), weight f g w p

private theorem chart_slice {N c} (hc : c.Proper) (f a g w : ℤ → ℂ) (ha : slot N a) :
    chart N c f a g w = ((c.q:ℂ)/N^2) *
      pair (box (2*N)) (slice N c f g w) (fun y => conj (a y)) := by
  rw [chart_plane hc f a g w ha]; congr 1
  unfold pair slice
  simp only [Complex.conj_conj, sum_mul]
  rw [← sum_fiberwise_of_maps_to (g:=height c) (t:=box (2*N)) (fun _ hp => height_mem hc hp)
    (fun p => weight f g w p * a (height c p))]
  apply sum_congr rfl; intro y _; apply sum_congr rfl; intro p hp
  rw [(mem_filter.mp hp).2]

private theorem weight_zero {N c} (hc : c.Proper) (f g w : ℤ → ℂ)
    (hf : slot N f) (hg : slot N g) (hw : slot N w) {p t} (hp : p ∈ plane N c)
    (hn : move c t p ∉ plane N c) : weight f g w (move c t p) = 0 := by
  have ho := on_move hc (mem_plane.mp hp).2.2.2 t
  by_cases hx : (move c t p).1 ∈ box N
  · by_cases hz : (move c t p).2.1 ∈ box N
    · have hs : (move c t p).2.2 ∉ box N := fun hs => hn (mem_plane.mpr ⟨hx,hz,hs,ho⟩)
      simp [weight,hw.2 _ hs]
    · simp [weight,hg.2 _ hz]
  · simp [weight,hf.2 _ hx]

private theorem slice_reindex {N c} (hc : c.Proper) (f g w : ℤ → ℂ)
    (hf : slot N f) (hg : slot N g) (hw : slot N w) {p} (hp : p ∈ plane N c) :
    slice N c f g w (height c p) =
      ∑ t ∈ box (2*N/c.q), weight f g w (move c t p) := by
  classical
  let T := box (2*N/c.q)
  calc
    _ = ∑ t ∈ T.filter (fun t => move c t p ∈ plane N c), weight f g w (move c t p) := by
      unfold slice
      apply sum_nbij' (fun b : Point => (b.1-p.1)/(c.q:ℤ)) (fun t => move c t p)
      · intro b hb
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        have hm := same_height hc (mem_plane.mp hp).2.2.2 (mem_plane.mp hb).2.2.2 he
        refine mem_filter.mpr ⟨time_mem hc (mem_plane.mp hp).1 ?_,hm.symm ▸ hb⟩
        change (move c ((b.1-p.1)/(c.q:ℤ)) p).1 ∈ box N
        rw [hm]; exact (mem_plane.mp hb).1
      · intro t ht
        exact mem_filter.mpr ⟨(mem_filter.mp ht).2,height_move ..⟩
      · intro b hb
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        exact same_height hc (mem_plane.mp hp).2.2.2 (mem_plane.mp hb).2.2.2 he
      · intro t _
        change (p.1+c.q*t-p.1)/(c.q:ℤ)=t
        rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ (qnz hc)]
      · intro b hb
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        rw [same_height hc (mem_plane.mp hp).2.2.2 (mem_plane.mp hb).2.2.2 he]
    _ = _ := by
      apply sum_subset (filter_subset ..); intro t ht hn
      exact weight_zero hc f g w hf hg hw hp (fun hm => hn (mem_filter.mpr ⟨ht,hm⟩))

/-- Exact expanded square on the enlarged coordinate contour. In particular the
shifted slots, not an additional interval or congruence mask, implement all crops. -/
theorem slice_energy {N c} (hc : c.Proper) (f g w : ℤ → ℂ)
    (hf : slot N f) (hg : slot N g) (hw : slot N w) :
    (energy (box (2*N)) (slice N c f g w) : ℂ) =
      ∑ t ∈ box (2*N/c.q), record N c f g w t := by
  classical
  rw [← pair_self]; unfold pair
  let B := slice N c f g w
  calc
    _ = ∑ y ∈ box (2*N), ∑ p ∈ (plane N c).filter (fun p => height c p=y),
          B (height c p) * conj (weight f g w p) := by
      apply sum_congr rfl; intro y _
      change B y * conj (∑ p ∈ (plane N c).filter (fun p => height c p=y), weight f g w p) = _
      rw [map_sum, mul_sum]; apply sum_congr rfl; intro p hp; rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ plane N c, B (height c p) * conj (weight f g w p) :=
      sum_fiberwise_of_maps_to (fun _ hp => height_mem hc hp) _
    _ = _ := by
      unfold record; rw [sum_comm]
      apply sum_congr rfl; intro p hp
      rw [← sum_mul, ← slice_reindex hc f g w hf hg hw hp]

private theorem box_card (N : ℕ) : (box N).card = 2*N+1 := by
  unfold MidpointCombGram773.box; rw [Int.card_Icc]; omega

private theorem nuisance_energy {N : ℕ} (a : ℤ → ℂ) (ha : slot N a) :
    energy (box (2*N)) (fun y => conj (a y)) ≤ 2*(N:ℝ)+1 := by
  unfold energy; simp only [Complex.norm_conj]
  have hs : MidpointCombGram773.box N ⊆ MidpointCombGram773.box (2*N) := by
    intro x hx; simp only [MidpointCombGram773.box,mem_Icc, Nat.cast_mul,Nat.cast_ofNat] at hx ⊢; omega
  rw [← sum_subset hs (fun x _ hx => by simp [ha.2 x hx])]
  calc
    _ ≤ ∑ _x ∈ box N, (1:ℝ) := by
      apply sum_le_sum; intro x _; nlinarith [ha.1 x,norm_nonneg (a x)]
    _ = _ := by simp [box_card]

/-- Native Cauchy bound with the signed sum of all genuine records on the right. -/
theorem chart_cauchy {N c} (hc : c.Proper) (f a g w : ℤ → ℂ)
    (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w) :
    ‖chart N c f a g w‖^2 ≤ ((c.q:ℝ)/N^2)^2 * (2*N+1) *
      ‖∑ t ∈ box (2*N/c.q), record N c f g w t‖ := by
  have he := congrArg norm (slice_energy hc f g w hf hg hw)
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (energy_nonneg ..)] at he
  rw [chart_slice hc f a g w ha, norm_mul, mul_pow,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  rw [←he, mul_assoc, mul_comm (2*(N:ℝ)+1)]
  gcongr
  apply (pair_sq_le ..).trans
  exact mul_le_mul_of_nonneg_left (nuisance_energy a ha) (energy_nonneg ..)

/-- The zero-shift count: for fixed `z`, the possible `s` occupy one class
modulo `q`. One representative per quotient block therefore suffices. -/
theorem plane_card {N c} (hc : c.Proper) (hN : c.q ≤ N) :
    (plane N c).card * c.q ≤ 9*N^2 := by
  have hq : (0:ℤ) < c.q := by exact_mod_cast hc.1
  let F (p : Point) := (p.2.1,(p.2.2+N)/(c.q:ℤ))
  have hh : (plane N c).card ≤ ((box N) ×ˢ Icc (0:ℤ) (((2*N/c.q:ℕ):ℤ))).card := by
    apply card_le_card_of_injOn F
    · intro p hp
      obtain ⟨_,hz,hs,_⟩ := mem_plane.mp hp
      obtain ⟨hl,hr⟩ := mem_Icc.mp hs
      refine mem_product.mpr ⟨hz,mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hq.le,?_⟩⟩
      rw [Int.natCast_ediv, Nat.cast_mul,Nat.cast_ofNat]
      exact Int.ediv_le_ediv hq (by omega)
    · rintro ⟨x,z,s⟩ hp ⟨x',z',s'⟩ hb he
      change (z,(s+(N:ℤ))/(c.q:ℤ))=(z',(s'+N)/(c.q:ℤ)) at he
      obtain ⟨rfl,hdiv⟩ := Prod.mk.inj he
      have ho := (mem_plane.mp hp).2.2.2
      have ho' := (mem_plane.mp hb).2.2.2
      change (c.q:ℤ)*x=c.u*z-c.v*s at ho
      change (c.q:ℤ)*x'=c.u*z-c.v*s' at ho'
      have hd : (c.q:ℤ) ∣ s'-s := by
        apply hc.2.2.2.2.1.isCoprime.dvd_of_dvd_mul_left
        exact ⟨x-x',by linear_combination ho'-ho⟩
      obtain ⟨k,hk⟩ := hd
      rw [show s'+N = (s+(N:ℤ))+(c.q:ℤ)*k by linarith, Int.add_mul_ediv_left _ _ hq.ne'] at hdiv
      have h0 : k=0 := by omega
      have hs : s'=s := by rw [h0,mul_zero] at hk; omega
      subst s'; have hx := mul_left_cancel₀ hq.ne' (ho.trans ho'.symm)
      simp [hx]
  rw [card_product,box_card,Int.card_Icc] at hh
  have hsmall : (plane N c).card ≤ (2*N+1)*(2*N/c.q+1) := by simpa only [sub_zero,Int.toNat_natCast_add_one] using hh
  calc
    _ ≤ ((2*N+1)*(2*N/c.q+1))*c.q := Nat.mul_le_mul_right _ hsmall
    _ = (2*N+1)*((2*N/c.q)*c.q+c.q) := by ring
    _ ≤ (3*N)*(3*N) := by
      apply Nat.mul_le_mul
      · have := hc.1; omega
      · have := Nat.div_mul_le_self (2*N) c.q; omega
    _ = _ := by ring

private theorem norm_weight {N : ℕ} (f g w : ℤ → ℂ)
    (hf : slot N f) (hg : slot N g) (hw : slot N w) (p : Point) : ‖weight f g w p‖ ≤ 1 := by
  simp only [weight,norm_mul,Complex.norm_conj]
  calc
    _ ≤ (1:ℝ)*(1*1) := by gcongr <;> first | exact hf.1 _ | exact hg.1 _ | exact hw.1 _
    _ = _ := by norm_num

/-- Uniform estimate for the diagonal record, with the lattice index saved. -/
theorem record_zero {N c} (hc : c.Proper) (hN : c.q ≤ N) (f g w : ℤ → ℂ)
    (hf : slot N f) (hg : slot N g) (hw : slot N w) :
    ‖record N c f g w 0‖ * c.q ≤ 9*(N:ℝ)^2 := by
  have he : ‖record N c f g w 0‖ ≤ (plane N c).card := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _p ∈ plane N c, (1:ℝ)*1 := by
        apply sum_le_sum; intro p _; rw [norm_mul,Complex.norm_conj]
        gcongr <;> exact norm_weight f g w hf hg hw _
      _ = _ := by simp
  calc
    _ ≤ ((plane N c).card:ℝ)*c.q := by gcongr
    _ ≤ _ := by exact_mod_cast plane_card hc hN

/-- The sign-flip of an actual ambiguity coefficient, including its translation phase. -/
theorem amb_neg {N : ℕ} (w : ℤ → ℂ) (hw : slot N w) (h : ℤ) (ξ : ℝ) :
    amb N w (-h) (-ξ) = e (ξ*(h:ℝ)) * conj (amb N w h ξ) := by
  classical
  let F (x : ℤ) := w (x+ -h) * conj (w x) * e (ξ*(x:ℝ))
  have hs (x : ℤ) (hx : F x ≠ 0) : x ∈ box N ∧ (Equiv.addRight (-h)) x ∈ box N := by
    constructor
    · by_contra hn; exact hx (by simp [F,hw.2 _ hn])
    · change x + -h ∈ box N
      by_contra hn; exact hx (by simp [F,hw.2 _ hn])
  unfold amb; simp only [neg_neg]
  change (∑ x ∈ box N, F x) = _
  rw [recrop (box N) (box N) (Equiv.addRight (-h)) F hs,map_sum,mul_sum]
  apply sum_congr rfl; intro y _
  rw [show (Equiv.addRight (-h)).symm y = y+h by change y- -h=y+h; abel]
  simp only [F,add_neg_cancel_right,map_mul,Complex.conj_conj,conj_e,neg_mul,neg_neg]
  rw [show ξ*((y+h:ℤ):ℝ) = ξ*h+ξ*y by push_cast; ring,e_add]; ring

theorem norm_amb_neg {N : ℕ} (w : ℤ → ℂ) (hw : slot N w) (h : ℤ) (ξ : ℝ) :
    ‖amb N w (-h) (-ξ)‖ = ‖amb N w h ξ‖ := by
  rw [amb_neg w hw h ξ,norm_mul,Complex.norm_conj,
      show ‖e (ξ*(h:ℝ))‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]

/-- The signed Fourier sample at a common ordinate; the last shift and ordinate
both have the opposite orientation. -/
def fourierRecord (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (t : ℤ) (ξ : ℝ) : ℂ :=
  amb N f (c.q*t) (c.q*ξ) * conj (amb N g (c.u*t) (c.u*ξ) *
    amb N w (-(c.v*t)) (-(c.v*ξ)))

private def mode (c : Dirs) (p : Point) : ℤ := -(c.q*p.1) + c.u*p.2.1 - c.v*p.2.2

private theorem triple_sum (B : Finset ℤ) (F G W : ℤ → ℂ) :
    (∑ x ∈ B,F x)*((∑ z ∈ B,G z)*(∑ s ∈ B,W s)) =
    ∑ p ∈ B ×ˢ (B ×ˢ B), F p.1*(G p.2.1*W p.2.2) := by
  rw [sum_product, sum_mul]; apply sum_congr rfl; intro x _
  rw [sum_product, sum_mul,mul_sum]; apply sum_congr rfl; intro z _
  rw [mul_sum,mul_sum]

private theorem fourier_expand (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (t : ℤ) (ξ : ℝ) :
    fourierRecord N c f g w t ξ = ∑ p ∈ (box N) ×ˢ ((box N) ×ˢ (box N)),
      weight f g w (move c t p) * conj (weight f g w p) * e (ξ*(mode c p:ℝ)) := by
  unfold fourierRecord
  rw [map_mul]; simp only [amb,map_sum]
  rw [triple_sum]; apply sum_congr rfl; rintro ⟨x,z,s⟩ _
  simp only [weight,move,map_mul,Complex.conj_conj,conj_e,neg_mul,neg_neg]
  rw [show ξ*((mode c (x,z,s):ℤ):ℝ) = -(c.q*ξ*(x:ℝ)) + c.u*ξ*z + -(c.v*ξ*s) by
    unfold mode; push_cast; ring,e_add,e_add]; ring

private theorem prod_ge {c : Dirs} (hc : c.Proper) : c.q ≤ c.prod := by
  calc
    c.q = c.q*1*1 := by simp
    _ ≤ c.q*c.u*c.v := Nat.mul_le_mul (Nat.mul_le_mul_left _ hc.2.1) hc.2.2.1

private theorem mode_lt {N : ℕ} {c : Dirs} (hc : c.Proper) {p : Point}
    (hp : p ∈ (box N) ×ˢ ((box N) ×ˢ (box N))) :
    |mode c p| < ((sampleL N * c.prod : ℕ):ℤ) := by
  obtain ⟨hx,hp⟩ := mem_product.mp hp
  obtain ⟨hz,hs⟩ := mem_product.mp hp
  have ab {r : ℕ} {x : ℤ} (hx : x ∈ box N) (hr : (r:ℤ) ≤ c.q) :
      |(r:ℤ)*x| ≤ (c.q:ℤ)*N := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hr (abs_le.mpr (mem_Icc.mp hx)) (abs_nonneg _) (by positivity)
  obtain ⟨hlx,hrx⟩ := abs_le.mp (ab hx (le_refl (c.q:ℤ)))
  obtain ⟨hlz,hrz⟩ := abs_le.mp (ab hz (legs_le hc).1)
  obtain ⟨hls,hrs⟩ := abs_le.mp (ab hs (legs_le hc).2)
  have hL : 3*N*c.q < sampleL N*c.prod := calc
    _ < sampleL N*c.q := Nat.mul_lt_mul_of_pos_right (by unfold sampleL; omega) hc.1
    _ ≤ _ := Nat.mul_le_mul_left _ (prod_ge hc)
  have hL' : 3*(N:ℤ)*c.q < ((sampleL N*c.prod:ℕ):ℤ) := by exact_mod_cast hL
  unfold mode; exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Exact discrete orthogonality for the raw integer plane, with no modulus or
Fourier completion loss. This holds without slot hypotheses. -/
theorem record_fourier (N : ℕ) {c : Dirs} (hc : c.Proper) (f g w : ℤ → ℂ) (t : ℤ) :
    let L := sampleL N * c.prod
    (∑ j ∈ range L, fourierRecord N c f g w t (ordinate L j)) = (L:ℂ)*record N c f g w t := by
  classical
  let L := sampleL N*c.prod
  change (∑ j ∈ range L, _) = (L:ℂ)*_
  simp_rw [fourier_expand]
  rw [sum_comm,record,plane,sum_filter,mul_sum]; apply sum_congr rfl; intro p hp
  rw [←mul_sum,show (∑ j ∈ range L, e (ordinate L j*(mode c p:ℝ))) =
    if mode c p = 0 then (L:ℂ) else 0 from geom_orth L _ (mode_lt hc hp)]
  have he : mode c p=0 ↔ On c p := by unfold mode On; omega
  by_cases h : On c p
  · rw [if_pos (he.mpr h),if_pos h]; ring
  · rw [if_neg (fun hm => h (he.mp hm)),if_neg h,mul_zero,mul_zero]

/-- Multiplying by the precise `q²/N³` normalization leaves the given
positive `P773Native.trilinear`, including the prescribed positive last shift. -/
theorem record_le_trilinear {N : ℕ} {c : Dirs} (hN : 0 < N) (hc : c.Proper)
    (f g w : ℤ → ℂ) (hw : slot N w) (t : ℤ) :
    ((c.q:ℝ)^2/N^3)*‖record N c f g w t‖ ≤ trilinear N c f g w t := by
  let L := sampleL N*c.prod
  let A (j : ℕ) := av N f (c.q*t) (c.q*ordinate L j) * av N g (c.u*t) (c.u*ordinate L j) *
    av N w (c.v*t) (c.v*ordinate L j)
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hL : (0:ℝ)< L := by
    have h1 : 0 < sampleL N := by unfold sampleL; omega
    exact_mod_cast Nat.mul_pos h1 (hc.1.trans_le (prod_ge hc))
  have hh : (L:ℝ)*‖record N c f g w t‖ ≤ (N:ℝ)^3 * ∑ j ∈ range L, A j := by
    calc
      _ = ‖(L:ℂ)*record N c f g w t‖ := by rw [norm_mul,Complex.norm_natCast]
      _ = _ := congrArg norm (record_fourier N hc f g w t).symm
      _ ≤ ∑ j ∈ range L, ‖fourierRecord N c f g w t (ordinate L j)‖ := norm_sum_le ..
      _ = _ := by
        rw [mul_sum]; apply sum_congr rfl; intro j _
        simp only [fourierRecord,norm_mul,Complex.norm_conj,norm_amb_neg w hw,A,av]
        field_simp
  change _ ≤ ((c.q:ℝ)^2/L)*(∑ j ∈ range L,A j)
  calc
    _ = ((c.q:ℝ)^2/(N^3*L))*((L:ℝ)*‖record N c f g w t‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (c.q:ℝ)^2/(N^3*L))
    _ = _ := by field_simp

/-- Raw finite chart bound. The `27*q/N` term is the zero shift only;
every remaining record is on the given nonzero time box and the native grid. -/
theorem chart_bound_strong {N : ℕ} {c : Dirs} (hc : c.Proper) (hN : c.q ≤ N)
    (f a g w : ℤ → ℂ) (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w) :
    ‖chart N c f a g w‖^2 ≤ 27*(c.q:ℝ)/N +
      3 * ∑ t ∈ times N c.q, trilinear N c f g w t := by
  let R := record N c f g w
  let D := (c.q:ℝ)^2/N^3
  let T := MidpointCombGram773.box (2*N/c.q)
  have hn : 0 < N := hc.1.trans_le hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hn
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hz : (0:ℤ) ∈ T := mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg _),Nat.cast_nonneg _⟩
  have sp : (∑ t ∈ T, ‖R t‖) = ‖R 0‖ + ∑ t ∈ times N c.q, ‖R t‖ := by
    rw [←sum_erase_add T (fun t => ‖R t‖) hz,add_comm,erase_eq]; rfl
  have sc : ((c.q:ℝ)/N^2)^2*(2*N+1) ≤ 3*D := calc
    _ ≤ ((c.q:ℝ)/N^2)^2*(3*N) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by dsimp only [D]; field_simp
  have head : D*‖R 0‖ ≤ 9*(c.q:ℝ)/N := calc
    _ = ((c.q:ℝ)/N^3)*(‖R 0‖*c.q) := by dsimp only [D]; ring
    _ ≤ ((c.q:ℝ)/N^3)*(9*N^2) :=
      mul_le_mul_of_nonneg_left (record_zero hc hN f g w hf hg hw) (by positivity)
    _ = _ := by field_simp
  have tail : D*(∑ t ∈ times N c.q, ‖R t‖) ≤ ∑ t ∈ times N c.q, trilinear N c f g w t := by
    rw [mul_sum]; exact sum_le_sum fun t _ => record_le_trilinear hn hc f g w hw t
  calc
    _ ≤ ((c.q:ℝ)/N^2)^2*(2*N+1)*‖∑ t ∈ T,R t‖ := chart_cauchy hc f a g w hf ha hg hw
    _ ≤ (3*D)*(∑ t ∈ T, ‖R t‖) := mul_le_mul sc (norm_sum_le ..) (norm_nonneg _) (by dsimp [D]; positivity)
    _ = 3*(D*‖R 0‖ + D*(∑ t ∈ times N c.q, ‖R t‖)) := by rw [sp]; ring
    _ ≤ 3*(9*(c.q:ℝ)/N + ∑ t ∈ times N c.q, trilinear N c f g w t) := by gcongr
    _ = _ := by ring

/-- The one-constant version (`C = 27`), using precisely the shared native kernels. -/
theorem chart_bound {N : ℕ} {c : Dirs} (hc : c.Proper) (hN : c.q ≤ N)
    (f a g w : ℤ → ℂ) (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w) :
    ‖chart N c f a g w‖^2 ≤ 27*(c.q:ℝ)/N +
      27 * ∑ t ∈ times N c.q, trilinear N c f g w t := by
  apply (chart_bound_strong hc hN f a g w hf ha hg hw).trans
  have ht (t : ℤ) : 0 ≤ trilinear N c f g w t := by unfold trilinear av; positivity
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 27)
    (sum_nonneg (fun t _ => ht t))) _

end
end P773ChartCS
