import Submission.Proof.ColorAPI21

/-! # Uniform savings in every fixed-length affordable sparse panel pattern. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1100000
noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace Erdos970.Panel21

def Budget (m : ℕ) : ℕ := 16*(m+1)

/-- One uniform transition price, in units `v` with endpoint gain `1/v`. -/
lemma sizes {m n:ℕ} {v : ℝ} (hv : 4 ≤ v) (hn : n ≤ m) :
    16*(v^4)^3*((4*v^4)^n)^2  ≤  v^(Budget m) := by
  have h1 : 1 ≤ v := by linarith
  have hx : 16 ≤ v^2 := by nlinarith
  have h4 : 4*v^4 ≤ v^5 := by nlinarith [mul_le_mul_of_nonneg_right hv (pow_nonneg (by linarith : 0 ≤ v) 4)]
  calc
    _  ≤  v^2*(v^4)^3*((v^5)^n)^2 := by gcongr
    _ = v^(14+(5*n)*2) := by simp only [pow_add,pow_mul]; ring
    _  ≤  _ := pow_le_pow_right₀ h1 (by unfold Budget; omega)

/--  ≤ 1/4 of the normalized error beyond a polynomially larger width. -/
lemma quarter_main {m n k : ℕ} {B v H M : ℝ} (hv : 4 ≤ v) (hm : (8*m:ℝ) ≤ v)
    (hn : n ≤ m) (hk : 0<k) (hB : 0 ≤ B) (hb : B ≤ v) (h : 0 ≤ H) (hM : 0 ≤ M) :
    (2*B*((n:ℝ)*(M*H/v^4)))^k  ≤  (M*H/v)^k / 4 := by
  have hv' : 0<v := by linarith
  have hmn : (n:ℝ) ≤ m := by exact_mod_cast hn
  have hh : 8*B*n  ≤  v^3 := by
    have h₂ := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ v)
    nlinarith [mul_le_mul hb hmn (Nat.cast_nonneg n) hv'.le,
      mul_le_mul_of_nonneg_left (show 1 ≤ v by linarith) (sq_nonneg v)]
  have h₁ : 2*B*(n*(M*H/v^4))  ≤  (M*H/v)/4 := by
    field_simp; nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ M*H)]
  calc
    _  ≤  ((M*H/v)/4)^k := by gcongr
    _ = (M*H/v)^k/4^k := div_pow ..
    _  ≤  _ := by gcongr; exact le_self_pow₀ (by norm_num) hk.ne'

lemma shape_bound {L : List Shelf} {P : ℝ} (hP : 0 ≤ P) (hp : ∀ s∈L, s.IsPrime)
    (hle : ∀ s∈L, ∀ p∈s.primes, (p:ℝ) ≤ P) : shape L  ≤  (4+P^2)^L.length := by
  induction L with
  | nil => simp [shape]
  | cons s L ih =>
    have hs := hle s (List.mem_cons_self ..)
    have hsub : s.primes⊆ Icc 1 ⌊P⌋₊ := fun p h => mem_Icc.mpr ⟨(hp s (List.mem_cons_self ..) p h).pos,Nat.le_floor (hs p h)⟩
    have hc : (s.primes.card:ℝ) ≤ P := by
      have h₁ : s.primes.card ≤ ⌊P⌋₊ := by simpa using card_le_card hsub
      exact (Nat.cast_le.mpr h₁).trans (Nat.floor_le hP)
    have hsum : s.primes.sum (fun p : ℕ => (p:ℝ)) ≤ P^2 := by
      grw [sum_le_sum hs]; simpa [nsmul_eq_mul,pow_two] using mul_le_mul_of_nonneg_right hc hP
    change (4+_)*shape L ≤ (4+P^2)^(L.length+1)
    rw [pow_succ' (4+P^2) L.length]
    have ht : 0 ≤ shape L := (one_le_families (L.map Shelf.bin) |>.trans' zero_le_one).trans_eq (families_map (fun t ht => hp t (List.mem_cons_of_mem _ ht)))
    exact mul_le_mul (by linarith) (ih (fun s hs => hp s (List.mem_cons_of_mem _ hs)) (fun s hs => hle s (List.mem_cons_of_mem _ hs))) ht (by positivity)

/-- The explicit scalar remainder becomes at most `1/4`, uniformly in all
input data of given polynomial size. -/
lemma small_remainder (J k : ℕ) : ∀ᶠ v : ℝ in atTop, ∀ N S B : ℝ,
    0 ≤ N → N ≤ v^J → 0 ≤ S → S ≤ v^J → 0 ≤ B → B ≤ v →
    (N*(B*S))^k*(2*N*(S*Real.exp (-(v^4))))  ≤  1/4 := by
  let n := (2*J+1)*(k+1)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n 1 zero_lt_one).eventually_le_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [ht,eventually_ge_atTop (4:ℝ)] with v hv' hv N S B h0 hN hs hS hb hB
  simp only [Real.rpow_natCast,neg_one_mul] at hv'
  have hv0 : 0 ≤ v := by linarith
  have he : Real.exp (-(v^4))  ≤  Real.exp (-v) := Real.exp_le_exp.mpr (neg_le_neg (le_self_pow₀ (by linarith) (by decide : (4:ℕ)≠0)))
  have hvJ : 0 ≤ v^J := pow_nonneg hv0 _
  have hbnd : N*(B*S)  ≤  v^(2*J+1) := by
    grw [hN,hB,hS]; rw [pow_succ, Nat.mul_comm 2 J, pow_mul]; ring_nf; rfl
  have hsmall : 2*N*S  ≤  v^(2*J+1) := by
    grw [hN,hS]; rw [pow_succ,Nat.mul_comm 2 J,pow_mul]; nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ v by linarith) (sq_nonneg (v^J))]
  calc
    _ = (N*(B*S))^k*((2*N*S)*Real.exp (-(v^4))) := by ring
    _  ≤  (v^(2*J+1))^k*(v^(2*J+1)*Real.exp (-v)) := by gcongr
    _ = v^n * Real.exp (-v) := by dsimp [n]; rw [pow_mul,pow_succ]; ring
    _  ≤  _ := hv'


lemma poly_shape {L : List Shelf} {m J : ℕ} {v : ℝ} (hv : 4 ≤ v) (hm : L.length ≤ m)
    (hp : ∀ s∈L, s.IsPrime) (hle : ∀ s∈L, ∀ p∈s.primes, (p:ℝ) ≤ v^J) :
    shape L ≤ v^((2*J+2)*m) := by
  have h1 : 1 ≤ v := by linarith
  have hj : 1 ≤ v^J := one_le_pow₀ h1
  have hJ : 4+(v^J)^2 ≤ v^(2*J+2) := by
    rw [pow_add, Nat.mul_comm 2 J,pow_mul]; nlinarith only [one_le_pow₀ hj (n:=2),
      mul_le_mul_of_nonneg_right (show 5 ≤ v^2 by nlinarith) (sq_nonneg (v^J))]
  refine (shape_bound (le_trans zero_le_one hj) hp hle).trans ?_
  rw [pow_mul]; grw [hJ]; exact pow_le_pow_right₀ (one_le_pow₀ h1) hm

def dev {c:ℕ} [NeZero c] (L : List Shelf) (A : Fin c → ∀p,Arc p) (S : Fin c→Finset ℕ) (u : Fin c→ℕ→ℝ) (i : ℕ) : ℝ :=
  ∑ j∈S (Fin.ofNat c i), u (Fin.ofNat c i) j * (obs L (A (Fin.ofNat c i)) i j - (L.map density).prod)

def NH (L : List Shelf) (N : ℕ) : ℝ := N*(L.map Shelf.h).prod

theorem base_saving (m J k : ℕ) (hk : 0<k) : ∀ᶠ v : ℝ in atTop,
    ∀ (c T : ℕ) [NeZero c] [NeZero T] (L : List Shelf) (N : ℕ) (A : Fin c → ∀p,Arc p)
       (S : Fin c→Finset ℕ) (u : Fin c→ℕ→ℝ), L.length ≤ m → (N:ℝ) ≤ v^J →
       (∀s∈L, ∀p∈s.primes, (p:ℝ) ≤ v^J) → c*period L ≤ T →
       Ready c (v^(Budget m)) L → v^(Budget m) ≤ NH L N →
       (∀x, S x ⊆ range N) → (∀ x j, j∈S x → |u x j| ≤ v) →
       avg (fun i : Fin T => |dev L A S u i|^k) ≤ (NH L N/v)^k := by
  let J' := (2*J+2)*m + J
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (8*m:ℝ),small_remainder J' k]
    with v hv hvm ht c T _ _ L N A S u hm hN hp hP H hr hS hu
  have hv' : 0<v := by linarith
  have hV : 1 ≤ v := by linarith
  have hh0 : 0 ≤ (L.map Shelf.h).prod := by rw [←price_map]; exact (price_pos H.allowed).le
  have hshape0 : 0 ≤ shape L := by rw [← families_map H.prime]; exact zero_le_one.trans (one_le_families _)
  have hb := color_moment (T:=T) A S u k hv'.le hu hS (one_le_pow₀ hV) H (sizes hv hm) hr
  have hn' : (N:ℝ) ≤ v^J' := hN.trans <| pow_le_pow_right₀ hV (by dsimp [J']; omega)
  have hshape := (poly_shape hv hm H.prime hp).trans (pow_le_pow_right₀ hV (by dsimp [J']; omega : (2*J+2)*m ≤ J'))
  have hh := ht _ _ _ (Nat.cast_nonneg N) hn' hshape0 hshape hv'.le le_rfl
  have hm1 := quarter_main (n:=L.length) (B:=v) hv hvm hm hk hv'.le le_rfl hh0 (Nat.cast_nonneg N)
  have hcl : (c:ℝ)*period L ≤ T := by exact_mod_cast hP
  have hT : (0:ℝ) < T := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne T))
  have hpre : 1+(c:ℝ)*period L/T ≤ 2 := by linarith [(div_le_one hT).mpr hcl]
  have hNH : 1 ≤ NH L N/v := (one_le_div hv').mpr ((le_self_pow₀ hV (by simp [Budget] : Budget m ≠ 0)).trans hr)
  change _ ≤ (NH L N/v)^k
  refine hb.trans ?_
  grw [hpre,hm1,hh]
  have hone := one_le_pow₀ (n:=k) hNH
  dsimp [NH] at hone ⊢; linarith


/-- For any strictly affordable logarithmic budget, there is a positive
power saved on the natural scale in *every* fixed positive moment,
uniformly in all actual prime colorings at that scale. -/
theorem standardized (m : ℕ) (δ : ℝ) (hd : 0<δ) : ∃ η:ℝ, 0<η ∧ ∀ J:ℝ, ∀ k:ℕ, 0<k →
    ∀ᶠ w : ℝ in atTop, ∀ (c T : ℕ) [NeZero c] [NeZero T] (L : List Shelf) (N : ℕ)
    (A : Fin c → ∀p,Arc p) (S : Fin c→Finset ℕ) (u : Fin c→ℕ→ℝ), L.length ≤ m →
    (N:ℝ) ≤ w^J → (∀s∈L, ∀p∈s.primes, (p:ℝ) ≤ w^J) → c*period L ≤ T →
    Ready c (w^δ) L → w^δ ≤ NH L N → (∀x, S x ⊆ range N) → (∀ x j, j∈S x → |u x j| ≤ w^η) →
    avg (fun i : Fin T => |dev L A S u i|^k) ≤ (NH L N/w^η)^k := by
  let η := δ/(Budget m:ℝ)
  have hM : (0:ℝ) < Budget m := by norm_cast; dsimp [Budget]; omega
  have hη : 0<η := div_pos hd hM
  refine ⟨η,hη,?_⟩; intro J k hk
  let J' := ⌈J/η⌉₊
  have hJ : J ≤ η*J' := by linarith [(div_le_iff₀ hη).mp (Nat.le_ceil (J/η))]
  have hbase := (tendsto_rpow_atTop hη).eventually (base_saving m J' k hk)
  filter_upwards [hbase, eventually_ge_atTop (1:ℝ)] with w h0 hw c T _ _ L N A S u hlen hN hp hP H hr hS hu
  have hK : (w^η)^(Budget m) = w^δ := by rw [← Real.rpow_mul_natCast (by linarith)]; dsimp [η]; field_simp
  have hW : w^J ≤ (w^η)^J' := by rw [← Real.rpow_mul_natCast (by linarith)]; exact Real.rpow_le_rpow_of_exponent_le hw hJ
  exact h0 c T L N A S u hlen (hN.trans hW) (fun b hb p hp' => (hp b hb p hp').trans hW) hP (hK ▸ H) (hK ▸ hr) hS hu

end Erdos970.Panel21
