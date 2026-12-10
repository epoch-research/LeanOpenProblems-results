import Submission.R970.FlowScale12

/-! # Literal increasing prime pairs: no abstract mask, product multiplicity or dummy transitions

This optional adapter fixes both the finite kernel and the raw product. A `Tilt` is just the
one-step scalar bounds (e.g. supplied by a Mertens proof); no path estimates in it.
-/
namespace LowerFlow12
open Finset Real
open scoped Classical
noncomputable section
namespace Flow
variable {S C : Type*} (D : Flow S C)

/-- For the *local* pattern input only, the other direction of the normalizer bound costs at
most `2^m`, not a factor raised to the length of a stopped history. -/
lemma raw_tilted_le (cap : ∀ z, D.K z ≤ 2*D.phi z) (x : S) (w : List C) :
    D.raw w * D.phi (D.last x w) ≤ 2^w.length * (D.prob x w * D.phi x) := by
  induction w generalizing x with
  | nil => simp [raw,last,prob]
  | cons a w ih =>
    have he : D.wt a * D.phi (D.next x a) ≤ D.edge x a * (2*D.phi x) := by
      calc _ = D.edge x a * D.K x := (div_mul_cancel₀ _ (D.K_pos _).ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_left (cap x) (D.edge_nn ..)
    simp only [raw,last,prob,List.length_cons,pow_succ]
    calc _ = D.wt a * (D.raw w * D.phi (D.last (D.next x a) w)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (ih _) (D.wt_nn a)
         _ = (2^w.length * D.prob (D.next x a) w) * (D.wt a * D.phi (D.next x a)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left he (by have := D.prob_nn (D.next x a) w; positivity)
         _ = _ := by ring

lemma local_tilt_sum (cap : ∀ z, D.K z ≤ 2*D.phi z) (m : ℕ) (mark : S → List C → Prop) (x : S) :
    ∑ w ∈ (D.words m x).filter (mark x), D.raw w * D.phi (D.last x w) ≤ (2^m * D.phi x) * D.q m mark x := by
  rw [D.q_eq_sum,mul_sum]; apply sum_le_sum; intro w hw
  have h := D.raw_tilted_le cap x w
  rw [((D.mem_words ..).1 (mem_filter.mp hw).1).1] at h; linarith only [h]
end Flow

namespace Pairs
abbrev Pair := ℕ × ℕ
def ell (p : ℕ) : ℝ := Real.log p
def band (a b : ℝ) := (Nat.primesLE ⌊Real.exp b⌋₊).filter (fun p => a < ell p)
lemma mem_band {a b : ℝ} {p : ℕ} : p ∈ band a b ↔ p.Prime ∧ a < ell p ∧ ell p ≤ b := by
  simp only [band,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨hp,hr⟩,hl⟩; exact ⟨hr,hl,(Real.log_le_iff_le_exp (Nat.cast_pos.mpr hr.pos)).2 hp⟩
  · rintro ⟨hr,hl,hh⟩; exact ⟨⟨(Real.log_le_iff_le_exp (Nat.cast_pos.mpr hr.pos)).1 hh,hr⟩,hl⟩

def pairs (Y t : ℝ) := (band t Y).biUnion fun p => (band (ell p) ((Y+ell p)/2)).image (fun q => (p,q))
lemma mem_pairs {Y t : ℝ} {p q : ℕ} : (p,q) ∈ pairs Y t ↔ p ∈ band t Y ∧ q ∈ band (ell p) ((Y+ell p)/2) := by
  simp [pairs]
lemma sum_pairs (Y t : ℝ) (f : Pair → ℝ) : ∑ e ∈ pairs Y t, f e =
    ∑ p ∈ band t Y, ∑ q ∈ band (ell p) ((Y+ell p)/2), f (p,q) := by
  rw [pairs,sum_biUnion]; swap
  · intro p _ r _ h; apply disjoint_left.mpr; rintro _ ha hb
    obtain ⟨q,_,rfl⟩ := mem_image.mp ha; obtain ⟨s,_,h'⟩ := mem_image.mp hb
    exact h (congrArg Prod.fst h').symm
  apply sum_congr rfl; intro p _; apply sum_image
  intro i _ j _ h; exact congrArg Prod.snd h

def wt (e : Pair) : ℝ := 1 / ((e.1:ℝ) * e.2)
def K (phi : ℝ → ℝ → ℝ) (Y t : ℝ) := ∑ p ∈ band t Y, (1/(p:ℝ)) *
    ∑ q ∈ band (ell p) ((Y+ell p)/2), (1/(q:ℝ)) * phi (Y+ell p+ell q) (ell q)

/-- Regular physical states; irrelevantly defined successors off `pairs` never enter the code set. -/
structure Reg (T : ℝ) where
  Y : ℝ
  t : ℝ
  big : T ≤ t
  regular : 3*t ≤ Y

def next {T : ℝ} (x : Reg T) (e : Pair) : Reg T :=
  if he : e ∈ pairs x.Y x.t then
    let h := mem_pairs.1 he
    let hp := mem_band.1 h.1
    let hq := mem_band.1 h.2
    ⟨x.Y + ell e.1 + ell e.2,ell e.2,(x.big.trans_lt (hp.2.1.trans hq.2.1)).le,by linarith [hq.2.2]⟩
  else x
lemma next_Y {T : ℝ} (x : Reg T) {e : Pair} (he : e ∈ pairs x.Y x.t) : (next x e).Y = x.Y+ell e.1+ell e.2 := by simp [next,he]
lemma next_t {T : ℝ} (x : Reg T) {e : Pair} (he : e ∈ pairs x.Y x.t) : (next x e).t = ell e.2 := by simp [next,he]

lemma norm_eq {T : ℝ} (phi : ℝ → ℝ → ℝ) (x : Reg T) :
    (∑ e ∈ pairs x.Y x.t, wt e * phi (next x e).Y (next x e).t) = K phi x.Y x.t := by
  rw [sum_pairs,K]; apply sum_congr rfl; intro p hp; rw [mul_sum]; apply sum_congr rfl; intro q hq
  have he := mem_pairs.mpr ⟨hp,hq⟩
  simp [next_Y x he,next_t x he,wt,one_div,mul_assoc,mul_comm]

structure Tilt (T : ℝ) where
  phi : ℝ → ℝ → ℝ
  pos : ∀ Y t, T ≤ t → 3*t ≤ Y → 0 < phi Y t
  cap : ∀ Y t, T ≤ t → 3*t ≤ Y → phi Y t ≤ Y^2/t
  norm : ∀ Y t, T ≤ t → 3*t ≤ Y → 1 ≤ K phi Y t / phi Y t ∧ K phi Y t / phi Y t ≤ 2

def model {T : ℝ} (V : Tilt T) (hT : 1 ≤ T) : Flow (Reg T) Pair where
  children x := pairs x.Y x.t
  next := next
  wt := wt
  Y := Reg.Y
  t := Reg.t
  phi x := V.phi x.Y x.t
  wt_nn e := by unfold wt; positivity
  Y_pos x := by linarith [x.big,x.regular]
  t_pos x := by linarith [x.big]
  phi_pos x := V.pos _ _ x.big x.regular
  phi_cap x := V.cap _ _ x.big x.regular
  subflow x := by
    rw [norm_eq]; simpa using (le_div_iff₀ (V.pos _ _ x.big x.regular)).1 (V.norm _ _ x.big x.regular).1
  advance x a ha := by
    obtain ⟨hp,hq⟩ := mem_pairs.1 ha; rw [next_Y x ha]; linarith [x.big,(mem_band.1 hp).2.1,(mem_band.1 hq).2.1]
  triple x a ha := by
    obtain ⟨hp,hq⟩ := mem_pairs.1 ha; rw [next_Y x ha]; linarith [(mem_band.1 hp).2.2,(mem_band.1 hq).2.2]
  inc x a ha := by
    obtain ⟨_,hq⟩ := mem_pairs.1 ha; rw [next_Y x ha,next_t x ha]; linarith [(mem_band.1 hq).2.1]
  mono_t x a ha := by
    obtain ⟨hp,hq⟩ := mem_pairs.1 ha; rw [next_t x ha]; exact ((mem_band.1 hp).2.1.trans (mem_band.1 hq).2.1).le

lemma model_upper {T : ℝ} (V : Tilt T) (hT : 1 ≤ T) (x : Reg T) : (model V hT).K x ≤ 2*(model V hT).phi x := by
  change (∑ e ∈ pairs x.Y x.t, wt e * V.phi (next x e).Y (next x e).t) ≤ _
  rw [norm_eq]; exact (div_le_iff₀ (V.pos _ _ x.big x.regular)).1 (V.norm _ _ x.big x.regular).2

def primes : List Pair → List ℕ
  | [] => []
  | (p,q)::w => p::q::primes w
def product (w : List Pair) := (primes w).prod
lemma primes_inj : Function.Injective primes := by
  intro u; induction u with
  | nil => intro v h; cases v <;> simp_all [primes]
  | cons e u ih =>
    intro v h; cases v with
    | nil => simp [primes] at h
    | cons f v => obtain ⟨p,q⟩ := e; obtain ⟨r,s⟩ := f; simp only [primes,List.cons.injEq] at h; simp [h.1,h.2.1,ih h.2.2]

/-- Minimal decoding API for independently supplied prime kernels, e.g. `Flow6.primeFlow`.
These are edge label identities only, not any assumption about paths or products. -/
structure Labels {S : Type*} (D : Flow S Pair) : Prop where
  cost : ∀ e, D.wt e = wt e
  admits : ∀ x p q, (p,q) ∈ D.children x → p.Prime ∧ q.Prime ∧ D.t x < ell p ∧ ell p < ell q ∧ D.t (D.next x (p,q)) = ell q

lemma model_labels {T : ℝ} (V : Tilt T) (hT : 1 ≤ T) : Labels (model V hT) := by
  refine ⟨fun _ => rfl,?_⟩; intro x p q he
  obtain ⟨h1,h2⟩ := mem_pairs.1 he
  obtain ⟨hp,hl,_⟩ := mem_band.1 h1
  obtain ⟨hq,hh,_⟩ := mem_band.1 h2
  exact ⟨hp,hq,hl,hh,next_t x he⟩

namespace Labels
variable {S : Type*} {D : Flow S Pair} (A : Labels D)
include A
lemma raw_recip (w : List Pair) : D.raw w = 1/(product w:ℝ) := by
  induction w with
  | nil => simp [Flow.raw,product,primes]
  | cons e w ih =>
    obtain ⟨p,q⟩ := e
    change D.wt (p,q) * D.raw w = _; rw [ih,A.cost]
    simp [wt,product,primes,one_div,mul_comm,mul_assoc]

/-- The actual decoded list consists of increasing primes, all later than the input log-threshold. -/
lemma valid_primes (x : S) {w : List Pair} (hw : D.Valid x w) :
    (∀ p ∈ primes w, p.Prime ∧ D.t x < ell p) ∧ (primes w).Pairwise (· < ·) := by
  induction w generalizing x with
  | nil => simp [primes]
  | cons e w ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨he,ht⟩ := hw
    obtain ⟨hp,hq,hpL,hpq,hnext⟩ := A.admits x p q he
    obtain ⟨hbig,hsort⟩ := ih (D.next x (p,q)) ht
    rw [hnext] at hbig
    have lt' {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (h : ell r < ell s) : r < s := by
      exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr hr.pos) (Nat.cast_pos.mpr hs.pos)).1 h
    constructor
    · intro r hr; simp only [primes,List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact ⟨hp,hpL⟩
      · exact ⟨hq,hpL.trans hpq⟩
      · exact ⟨(hbig r hr).1,(hpL.trans hpq).trans (hbig r hr).2⟩
    · simp only [primes,List.pairwise_cons]; refine ⟨?_,?_,hsort⟩
      · intro r hr; rcases List.mem_cons.mp hr with rfl | hr
        · exact lt' hp hq hpq
        · exact lt' hp (hbig r hr).1 (hpq.trans (hbig r hr).2)
      · intro r hr; exact lt' hq (hbig r hr).1 (hbig r hr).2

lemma recover (x : S) {w : List Pair} (h : D.Valid x w) : (product w).primeFactorsList = primes w := by
  obtain ⟨hprime,horder⟩ := A.valid_primes x h
  have hperm := Nat.primeFactorsList_unique (n:=product w) (l:=primes w) rfl (fun p hp => (hprime p hp).1)
  exact hperm.symm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise (horder.imp (fun hp => hp.le))

/-- Strong physical output: distinct natural prime products, with NO word-to-product multiplicity. -/
theorem product_mass {m : ℕ} {c lo hi L : ℝ} (hm : 0 < m) (hc : 0 < c) (W : Flow.Window m c lo hi L)
    (mark : S → List Pair → Prop)
    (hq : ∀ z : S, lo ≤ D.Y z → D.Y z ≤ hi → c*D.t z/D.Y z ≤ D.q m mark z)
    (x : S) (hx : D.Y x ≤ lo) :
    D.phi x/(12*L) ≤ ∑ d ∈ (D.prefixes m mark lo hi L x).image product, 1/(d:ℝ) := by
  have h := D.marked_mass hm hc W mark hq x hx
  rw [sum_image]; swap
  · intro u hu v hv he
    have hu' := D.valid_of_codes _ _ hu; have hv' := D.valid_of_codes _ _ hv
    exact primes_inj ((A.recover x hu').symm.trans ((congrArg Nat.primeFactorsList he).trans (A.recover x hv')))
  simpa only [A.raw_recip] using h

end Labels

variable {T : ℝ} (V : Tilt T) (hT : 1 ≤ T)
lemma raw_recip (w : List Pair) : (model V hT).raw w = 1/(product w:ℝ) := (model_labels V hT).raw_recip w
lemma valid_primes (x : Reg T) {w : List Pair} (hw : (model V hT).Valid x w) :
    (∀ p ∈ primes w, p.Prime ∧ x.t < ell p) ∧ (primes w).Pairwise (· < ·) := (model_labels V hT).valid_primes x hw
lemma recover (x : Reg T) {w : List Pair} (hw : (model V hT).Valid x w) :
    (product w).primeFactorsList = primes w := (model_labels V hT).recover x hw

/-- Strong physical output: distinct natural prime products, with NO word-to-product multiplicity. -/
theorem product_mass {m : ℕ} {c lo hi L : ℝ} (hm : 0 < m) (hc : 0 < c) (W : Flow.Window m c lo hi L)
    (mark : Reg T → List Pair → Prop)
    (hq : ∀ z : Reg T, lo ≤ z.Y → z.Y ≤ hi → c*z.t/z.Y ≤ (model V hT).q m mark z)
    (x : Reg T) (hx : x.Y ≤ lo) :
    V.phi x.Y x.t/(12*L) ≤ ∑ d ∈ ((model V hT).prefixes m mark lo hi L x).image product, 1/(d:ℝ) := (model_labels V hT).product_mass hm hc W mark hq x hx

end Pairs
end
end LowerFlow12
