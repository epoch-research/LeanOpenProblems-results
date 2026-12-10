import Submission.FrameWindowMass

/-! # The shift Cauchy estimate for the actual split frames

The fourth slot is stationary, and the other three translate by the exact signed minors.
The square enclosing the three-factor supports (and all their kernel translates) is
certified by the orthogonal pair. No primitivity or parity assumption is needed here.
-/

noncomputable section
namespace Erdos773.FrameWindow
open Finset ComplexConjugate

abbrev Pt := ℤ × ℤ

def box (N : ℕ) : Finset ℤ := Icc (-(N:ℤ)) N
def square (N : ℕ) : Finset Pt := box N ×ˢ box N

theorem mem_box (N : ℕ) (x : ℤ) : x ∈ box N ↔ |x| ≤ N := by simp [box,abs_le]
@[simp] theorem card_box (N : ℕ) : (box N).card = 2*N+1 := by simp only [box,Int.card_Icc]; omega
@[simp] theorem card_square (N : ℕ) : (square N).card = (2*N+1)^2 := by simp [square,sq]

def dir (m n : ℤ) : Pt := (m,-n)
def lin1 (m n : ℤ) (v : Pt) := m*v.1+n*v.2
def lin2 (m n : ℤ) (v : Pt) := n*v.1-m*v.2
def lin3 (m n : ℤ) (v : Pt) := m*v.1-n*v.2
def lin4 (m n : ℤ) (v : Pt) := n*v.1+m*v.2

def three (m n : ℤ) (f g h : ℤ → ℂ) (v : Pt) := f (lin1 m n v) * g (lin2 m n v) * h (lin3 m n v)
def derivative (f : ℤ → ℂ) (a x : ℤ) := f (x+a) * conj (f x)

/-- Literally the physical f118 flat-count expression, normalized by `k=D/N²`
rather than by the number of lattice points in the enclosing square. -/
def count (k : ℝ) (m n a : ℤ) (f g h : ℤ → ℂ) := (k:ℂ) * ∑' v : Pt,
    derivative f ((m^2-n^2)*a) (lin1 m n v) * derivative g ((2*m*n)*a) (lin2 m n v) *
    derivative h ((m^2+n^2)*a) (lin3 m n v)

theorem lin_shift (m n a : ℤ) (v : Pt) :
    lin1 m n (v+a•dir m n) = lin1 m n v + (m^2-n^2)*a ∧
    lin2 m n (v+a•dir m n) = lin2 m n v + (2*m*n)*a ∧
    lin3 m n (v+a•dir m n) = lin3 m n v + (m^2+n^2)*a ∧
    lin4 m n (v+a•dir m n) = lin4 m n v := by
  rcases v with ⟨x,y⟩; dsimp [lin1,lin2,lin3,lin4,dir]; constructor; · ring
  constructor; · ring
  constructor <;> ring

theorem count_eq (k : ℝ) (m n a : ℤ) (f g h : ℤ → ℂ) :
    count k m n a f g h = (k:ℂ)*corr (three m n f g h) (dir m n) a := by
  unfold count corr; congr 1; apply tsum_congr; intro v
  have E := lin_shift m n a v
  simp only [three,derivative,E.1,E.2.1,E.2.2.1,map_mul]; ring

/-- Basic unshifted support using `(P1,P2)` only. -/
theorem in_square_of_lin {m n : ℤ} {N M L : ℕ} (hM : 0<M) (hN : N≤M*L)
    (hmag : (M:ℤ)^2 ≤ m^2+n^2) {v : Pt}
    (h1 : lin1 m n v ∈ box N) (h2 : lin2 m n v ∈ box N) : v ∈ square (2*L) := by
  have hn' : (N:ℤ) ≤ M*(L:ℤ) := by exact_mod_cast hN
  have hN2 : (N:ℤ)^2 ≤ (M*(L:ℤ))^2 := by gcongr
  have hh1 := abs_le.mp ((mem_box N _).1 h1)
  have hh2 := abs_le.mp ((mem_box N _).1 h2)
  have h1' := sq_le_sq' hh1.1 hh1.2
  have h2' := sq_le_sq' hh2.1 hh2.2
  have hid : (lin1 m n v)^2+(lin2 m n v)^2 = (m^2+n^2)*(v.1^2+v.2^2) := by unfold lin1 lin2; ring
  have hh : ((M:ℤ)^2)*(v.1^2+v.2^2) ≤ (M:ℤ)^2 * (2*(L:ℤ)^2) := calc
    _ ≤ (m^2+n^2)*(v.1^2+v.2^2) := by gcongr
    _ ≤ _ := by rw [← hid]; nlinarith
  have hb := le_of_mul_le_mul_left hh (by positivity : 0 < (M:ℤ)^2)
  apply mem_product.mpr; simp only [mem_box,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp; rw [sq_abs]; nlinarith [sq_nonneg v.2,sq_nonneg (L:ℤ)]
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp; rw [sq_abs]; nlinarith [sq_nonneg v.1,sq_nonneg (L:ℤ)]

/-- The full moving product is zero outside `square(2L)` for compact first two words. -/
theorem three_off {m n : ℤ} {N M L : ℕ} (hM : 0<M) (hN : N≤M*L)
    (hmag : (M:ℤ)^2 ≤ m^2+n^2) (f g h : ℤ → ℂ)
    (hf : ∀ x ∉ box N, f x=0) (hg : ∀ x ∉ box N, g x=0) :
    ∀ v ∉ square (2*L), three m n f g h v = 0 := by
  intro v hv; by_cases h1 : lin1 m n v ∈ box N
  · have h2 : lin2 m n v ∉ box N := fun h2 ↦ hv (in_square_of_lin hM hN hmag h1 h2)
    simp [three,hg _ h2]
  · simp [three,hf _ h1]

/-- The same square for every shift in the averaging kernel, before differencing. -/
theorem translated_off {m n : ℤ} {N M L H : ℕ} (hM : 0<M) (hN : N≤M*L) (hH : H*M≤L)
    (hmag : (M:ℤ)^2 ≤ m^2+n^2) (hm : |m|≤2*(M:ℤ)) (hn : |n|≤2*(M:ℤ))
    (f g h : ℤ → ℂ) (hf : ∀ x ∉ box N, f x=0) (hg : ∀ x ∉ box N, g x=0) :
    ∀ a ∈ shifts H, ∀ v ∉ square (4*L), three m n f g h (v+a•dir m n)=0 := by
  intro a ha v hv; apply three_off hM hN hmag f g h hf hg; intro hh
  obtain ⟨h1,h2⟩ := mem_product.mp hh
  have ha' := mem_Ico.mp ha
  have hH' : (H:ℤ)*M ≤ L := by exact_mod_cast hH
  have hshift {r : ℤ} (hr : |r|≤2*(M:ℤ)) : |a*r|≤2*(L:ℤ) := by
    rw [abs_mul, abs_of_nonneg ha'.1]; calc
      a*|r| ≤ (H:ℤ)*(2*(M:ℤ)) := mul_le_mul ha'.2.le hr (abs_nonneg _) (Int.natCast_nonneg _)
      _ ≤ _ := by linarith
  apply hv; apply mem_product.mpr
  rw [mem_box] at h1 h2 ⊢; rw [mem_box]
  dsimp [dir] at h1 h2; simp only [mul_neg, Nat.cast_ofNat,Nat.cast_mul] at h1 h2 ⊢
  have hsa := abs_le.mp (hshift hm); have hsb := abs_le.mp (hshift hn)
  simp only [abs_le] at h1 h2 ⊢; omega

/-- Crude unshifted-volume control of a count at lag zero. Only two of the words have
compact support; the other may be non-compact. -/
theorem zero_count_le {k : ℝ} (hk : 0≤k) {m n : ℤ} {N M L : ℕ} (hM : 0<M) (hN : N≤M*L)
    (hmag : (M:ℤ)^2 ≤ m^2+n^2) (f g h : ℤ → ℂ)
    (hf : ∀ x ∉ box N, f x=0) (hg : ∀ x ∉ box N, g x=0)
    (hf' : ∀ x, ‖f x‖≤1) (hg' : ∀ x, ‖g x‖≤1) (hh' : ∀ x, ‖h x‖≤1) :
    ‖count k m n 0 f g h‖ ≤ k*(4*(L:ℝ)+1)^2 := by
  have hB (v) : ‖three m n f g h v‖ ≤ 1 := by
    unfold three; simp only [norm_mul]; simpa using mul_le_mul
      (mul_le_mul (hf' _) (hg' _) (norm_nonneg _) zero_le_one) (hh' _) (norm_nonneg _) (by positivity : 0≤(1:ℝ)*1)
  have hoff := three_off hM hN hmag f g h hf hg
  rw [count_eq]; unfold corr; simp only [zero_smul,add_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk]
  rw [tsum_eq_sum (s := square (2*L)) (fun v hv ↦ by simp [hoff v hv])]
  apply mul_le_mul_of_nonneg_left _ hk; calc
    _ ≤ ∑ _v ∈ square (2*L), (1:ℝ) := (norm_sum_le ..).trans (sum_le_sum fun v _ ↦ by
      simp only [norm_mul,RCLike.norm_conj]; simpa using mul_le_mul (hB v) (hB v) (norm_nonneg _) zero_le_one)
    _ = _ := by simp; ring

/-- Incl. integer floors and support geometry: the shifted square has volume ≤81 L²,
and the unshifted square has volume ≤25 L². -/
theorem square_mass {L : ℕ} (hL : 0<L) :
    (1/(L:ℝ)^2) * (square (4*L)).card ≤ 81 ∧ (1/(L:ℝ)^2) * (4*(L:ℝ)+1)^2 ≤ 25 := by
  have hh : 1≤(L:ℝ) := by exact_mod_cast hL
  simp only [card_square,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    one_div, inv_mul_eq_div]; constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ((L:ℝ)-1)]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ((L:ℝ)-1)]

/-- Pointwise in a short frame; any signed Fourier expansion of the actual box is
allowed.  On the right only true flat triads on non-wrapping `ℤ²` occur. The sole
lost volume factor is 81, independently of `N,M,L,H` and the widths of the windows. -/
theorem bounded_row {ι : Type*} (I : Finset ι) (c : ι → ℂ) (χ : ι → AddChar Pt ℂ)
    {J : ℝ} (hc : ∑ j ∈ I, ‖c j‖ ≤ J) (hχ : ∀ j ∈ I, ∀ v, ‖χ j v‖=1)
    {N M L H : ℕ} (hM : 0<M) (hL : 0<L) (hH : 0<H) (hN : N≤M*L) (hHM : H*M≤L)
    {m n : ℤ} (hmag : (M:ℤ)^2 ≤ m^2+n^2) (hm : |m|≤2*(M:ℤ)) (hn : |n|≤2*(M:ℤ))
    (f g h e : ℤ → ℂ) (hf : ∀ x ∉ box N, f x=0) (hg : ∀ x ∉ box N, g x=0) (he : ∀ x, ‖e x‖≤1)
    (test : ℂ) (repr : test = ∑ j ∈ I, c j * ((∑' v : Pt,
       χ j v * (e (lin4 m n v)*three m n f g h v)) / (L:ℂ)^2)) :
    ‖test‖^2 ≤ (81*J^2) * ∑ a ∈ lags H, lagWeight H a * ‖count (1/(L:ℝ)^2) m n a f g h‖ := by
  have hs := translated_off hM hN hHM hmag hm hn f g h hf hg
  have Hs := mixture_bound I (square (4*L)) hH (dir m n) c χ (e ∘ lin4 m n) (three m n f g h)
    (k := 1/(L:ℝ)^2) (by positivity) hc hχ (fun v _ ↦ he _) (fun a _ v ↦ congrArg e (lin_shift m n a v).2.2.2) hs
  rw [repr]; simp_rw [count_eq]
  have repr' (j) : ((∑' v : Pt, χ j v * (e (lin4 m n v)*three m n f g h v)) / (L:ℂ)^2) =
      (((1/(L:ℝ)^2):ℝ):ℂ)*twisted (χ j) (e ∘ lin4 m n) (three m n f g h) := by
    unfold twisted; simp only [Function.comp_apply,mul_assoc,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_natCast,Complex.ofReal_one]; ring
  simp_rw [repr']; apply Hs.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ ↦ mul_nonneg (lagWeight_nonneg _ _) (norm_nonneg _))
  rw [mul_comm (81:ℝ)]; exact mul_le_mul_of_nonneg_left (square_mass hL).1 (sq_nonneg _)

/-- The half-frame from two positive primes in one dyadic interval meets these size
conditions, with no gcd or off-diagonal hypothesis in this geometric step. -/
theorem half_sizes {M : ℕ} {p q : ℤ} (hp : p ∈ Icc (M:ℤ) (2*M)) (hq : q ∈ Icc (M:ℤ) (2*M)) :
    let m := (p+q)/2; let n := (p-q)/2
    (M:ℤ)^2 ≤ m^2+n^2 ∧ |m|≤2*(M:ℤ) ∧ |n|≤2*(M:ℤ) := by
  obtain ⟨hp,hp'⟩ := mem_Icc.mp hp; obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  dsimp; have hh : (M:ℤ)≤(p+q)/2 := by omega
  refine ⟨(show (M:ℤ)^2 ≤ ((p+q)/2)^2 by gcongr).trans (by linarith [sq_nonneg ((p-q)/2)]),?_,?_⟩ <;> rw [abs_le] <;> omega

theorem physical_scale {M L : ℕ} (hM : M≠0) : (M:ℝ)^2 / ((M*L:ℕ):ℝ)^2 = 1/(L:ℝ)^2 := by
  push_cast; rw [mul_pow]; field_simp

end Erdos773.FrameWindow
