import FormalConjecturesUtil

/-! Ordinary radix-digit squared norms on the affine fibres of a torus tag. -/

namespace Erdos138.Tag

open Finset

/-- The tail remaining after removing the bottom `r` radix-`B` places. -/
def tailI (B n r : ℕ) : ℤ := (n / B^r : ℕ)

/-- Integer-valued radix digits, indexed starting at the units digit. -/
def digitI (B n r : ℕ) : ℤ := (n / B^r % B : ℕ)

lemma digitI_eq (B n r : ℕ) : digitI B n r = tailI B n r - B * tailI B n (r+1) := by
  have h := Nat.mod_add_div (n / B ^ r) B
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at h
  have h' : digitI B n r + B * tailI B n (r+1) = tailI B n r := by
    dsimp [digitI,tailI]; exact_mod_cast h
  omega

lemma digitI_bounds {B : ℕ} (hB : 0 < B) (n r : ℕ) : 0 ≤ digitI B n r ∧ digitI B n r < B := by
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ hB)⟩

lemma digitI_sum (B n m : ℕ) :
    ∑ i ∈ range m, (B : ℤ)^i * digitI B n i = n - (B : ℤ)^m * tailI B n m := by
  induction m with
  | zero => simp [tailI]
  | succ m ih => rw [sum_range_succ, ih, digitI_eq, pow_succ]; ring

lemma digitI_inj {B m x y : ℕ} (hx : x < B^m) (hy : y < B^m)
    (he : ∀ i < m, digitI B x i = digitI B y i) : x = y := by
  have h := sum_congr (s₁ := range m) rfl fun i hi => congrArg ((B : ℤ)^i * ·) (he i (mem_range.mp hi))
  rw [digitI_sum,digitI_sum] at h
  simpa [tailI,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy] using h

/-- Linear-time torus input for tag coordinate `i`. Thus the first coordinate has denominator `B`,
not `1`. -/
noncomputable def radixCoord (B n i : ℕ) : ℝ := n / (B : ℝ)^(i+1)

lemma floor_coord_add (B a d i t : ℕ) :
    ⌊radixCoord B a i + (t : ℝ) * radixCoord B d i⌋ = tailI B (a+t*d) (i+1) := by
  have ht : radixCoord B a i + (t : ℝ)*radixCoord B d i = (((a+t*d : ℕ) : ℚ) / (B^(i+1) : ℕ) : ℚ) := by
    dsimp only [radixCoord]
    push_cast
    ring
  rw [ht, Rat.floor_cast, Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat]
  rfl

/-- Affine tail slopes: the zeroth tail grows by `g*d` in one step of the tag fibre. -/
def tailInc {m : ℕ} (d g : ℕ) (u : Fin m → ℤ) : ℕ → ℤ
  | 0 => (g : ℤ)*d
  | r+1 => if h : r < m then u ⟨r,h⟩ else 0

/-- A common integer direction vector for all nonempty tag fibres. -/
def digitInc {m : ℕ} (B d g : ℕ) (u : Fin m → ℤ) (r : ℕ) : ℤ :=
  tailInc d g u r - B * tailInc d g u (r+1)

lemma digitI_affine {m B a d g t j : ℕ} (u : Fin m → ℤ)
    (h : ∀ i : Fin m,
      ⌊radixCoord B a i + ((t+j*g : ℕ) : ℝ) * radixCoord B d i⌋ =
        ⌊radixCoord B a i + (t : ℝ) * radixCoord B d i⌋ + j * u i)
    (r : ℕ) (hr : r < m) :
    digitI B (a+(t+j*g)*d) r = digitI B (a+t*d) r + j * digitInc B d g u r := by
  have ht (b : ℕ) (hb : b ≤ m) :
      tailI B (a+(t+j*g)*d) b = tailI B (a+t*d) b + j * tailInc d g u b := by
    cases b with
    | zero => simp [tailI,tailInc]; ring
    | succ i =>
      have hi : i < m := by omega
      simpa only [floor_coord_add, tailInc, dif_pos hi] using h ⟨i,hi⟩
  rw [digitI_eq,digitI_eq,ht r hr.le,ht (r+1) hr,digitInc]
  ring

/-- Positive quadratic readout of the `m` ordinary radix digits. -/
def digitNorm (m B n : ℕ) : ℤ := ∑ r ∈ range m, digitI B n r ^ 2

/-- Coefficients of the squared-norm polynomial. -/
def quadLead {m : ℕ} (B d g : ℕ) (u : Fin m → ℤ) : ℤ :=
  ∑ r ∈ range m, digitInc B d g u r ^ 2

def quadLinear {m : ℕ} (B d g : ℕ) (u : Fin m → ℤ) (x : ℕ) : ℤ :=
  ∑ r ∈ range m, 2 * digitI B x r * digitInc B d g u r

lemma digitNorm_affine {m B a d g t j : ℕ} (u : Fin m → ℤ)
    (h : ∀ i : Fin m,
      ⌊radixCoord B a i + ((t+j*g : ℕ) : ℝ) * radixCoord B d i⌋ =
        ⌊radixCoord B a i + (t : ℝ) * radixCoord B d i⌋ + j * u i) :
    digitNorm m B (a+(t+j*g)*d) =
      quadLead B d g u * (j:ℤ)^2 + quadLinear B d g u (a+t*d) * j + digitNorm m B (a+t*d) := by
  simp only [digitNorm,quadLead,quadLinear,sum_mul,←sum_add_distrib]
  apply sum_congr rfl; intro r hr
  rw [digitI_affine u h r (mem_range.mp hr)]; ring

/-- Certify the shared leading coefficient from any *one* repeated tag with gap `g`.
The output bounds hold on *all* fibres, including singletons. -/
theorem quadLead_bounds {m B a d g t : ℕ} (hB : 0 < B) (hd : 0 < d) (hg : 0 < g)
    (hfit : a+(t+g)*d < B^m) (u : Fin m → ℤ)
    (h : ∀ i : Fin m,
      ⌊radixCoord B a i + ((t+g : ℕ) : ℝ) * radixCoord B d i⌋ =
        ⌊radixCoord B a i + (t : ℝ) * radixCoord B d i⌋ + u i) :
    0 < quadLead B d g u ∧ quadLead B d g u ≤ (m:ℤ) * B^2 ∧
    (∀ x, |quadLinear B d g u x| ≤ 2*(m:ℤ)*B^2) ∧
    (∀ x, 0 ≤ digitNorm m B x ∧ digitNorm m B x ≤ (m:ℤ)*B^2) := by
  have hstep (r : ℕ) (hr : r < m) : digitI B (a+(t+g)*d) r = digitI B (a+t*d) r + digitInc B d g u r := by
    have hh := digitI_affine (a:=a) (d:=d) (g:=g) (t:=t) (j:=1) u (by simpa using h) r hr
    simpa using hh
  have hdif (r : ℕ) (hr : r < m) : |digitInc B d g u r| ≤ B := by
    have e := hstep r hr
    obtain ⟨ha,hb⟩ := digitI_bounds hB (a+(t+g)*d) r
    obtain ⟨hc,hd'⟩ := digitI_bounds hB (a+t*d) r
    exact abs_le.mpr (by omega)
  have hne : ∃ r < m, digitInc B d g u r ≠ 0 := by
    by_contra! hn
    have hp : 0 < g*d := Nat.mul_pos hg hd
    have hf : a+t*d < a+(t+g)*d := by rw [Nat.add_mul]; omega
    exact hf.ne ((digitI_inj hfit (hf.trans hfit) fun i hi => by simpa [hn i hi] using hstep i hi).symm)
  obtain ⟨r,hr,hn⟩ := hne
  refine ⟨(sq_pos_of_ne_zero hn).trans_le (single_le_sum (fun i _hi => sq_nonneg (digitInc B d g u i)) (mem_range.mpr hr)), ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ _r ∈ range m, (B:ℤ)^2 := sum_le_sum fun i hi =>
        let h := abs_le.mp (hdif i (mem_range.mp hi))
        sq_le_sq' h.1 h.2
      _ = _ := by simp
  · intro x
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ range m, 2 * (B:ℤ)^2 := by
        apply sum_le_sum; intro i hi
        have hd' := digitI_bounds hB x i
        rw [abs_mul,abs_mul,abs_of_nonneg hd'.1]
        norm_num
        nlinarith [mul_le_mul hd'.2.le (hdif i (mem_range.mp hi)) (abs_nonneg _) (by positivity : (0:ℤ) ≤ B)]
      _ = _ := by simp; ring
  · intro x
    refine ⟨sum_nonneg fun i _ => sq_nonneg _,?_⟩
    calc
      _ ≤ ∑ _r ∈ range m, (B:ℤ)^2 := sum_le_sum fun i _ =>
        let hb := digitI_bounds hB x i
        (sq_le_sq₀ hb.1 (by positivity)).mpr hb.2.le
      _ = _ := by simp

end Erdos138.Tag
