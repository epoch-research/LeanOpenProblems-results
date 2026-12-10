import Mathlib

/-! Integer capacity margins in one dense-core elimination. -/
namespace Erdos184.DenseBudget

/-- `scale q A i` is the local volume scale `⌊q/A^i⌋`. -/
def scale (q A i : ℕ) : ℕ := q / A^i

variable {q A : ℕ}

structure Room (q A : ℕ) : Prop where
  largeA : 64 ≤ A
  depth : A^100 ≤ q

@[simp] theorem scale_zero (q A : ℕ) : scale q A 0 = q := by simp [scale]

@[simp] theorem scale_one (q A : ℕ) : scale q A 1 = q / A := by simp [scale]

theorem scale_add (q A j k : ℕ) : scale q A (j+k) = (scale q A j) / A^k := by
  simp [scale, Nat.div_div_eq_div_mul, pow_add]

theorem scale_mul_pow (q A j k : ℕ) : scale q A (j+k) * A^k ≤ scale q A j := by
  rw [scale_add]; exact Nat.div_mul_le_self _ _

theorem scale_pos (h : Room q A) {i : ℕ} (hi : i ≤ 100) : 0 < scale q A i := by
  have hp : 0 < A := by have := h.largeA; omega
  exact Nat.div_pos (le_trans (Nat.pow_le_pow_right hp hi) h.depth) (pow_pos hp _)

theorem scale_antitone (_h : Room q A) : Antitone (scale q A) := by
  intro i j hij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [scale_add]
  exact Nat.div_le_self _ _

theorem base_le_scaled (h : Room q A) {j : ℕ} (hj : j ≤ 100) : q ≤ 2*scale q A j*A^j := by
  have hdiv := Nat.mod_add_div q (A^j)
  have hA : 0 < A := by have := h.largeA; omega
  have hmod := Nat.mod_lt q (pow_pos hA j)
  have hs := scale_pos h hj
  change 0 < q / A^j at hs
  dsimp [scale]
  have h1 : A^j ≤ A^j*(q/A^j) := by
    simpa using Nat.mul_le_mul_left (A^j) hs
  nlinarith

/-- Multiplying a finer scale by `a*A^k` still fits the coarse scale provided `a ≤ A`
and `j + k + 1 ≤ i`. -/
theorem shift (h : Room q A) {a i j k : ℕ} (ha : a ≤ A) (hi : j+k+1 ≤ i) :
    a * scale q A i * A^k ≤ scale q A j := by
  have h1 := scale_mul_pow q A j (k+1)
  calc
    a * scale q A i * A^k ≤ A * scale q A (j+(k+1)) * A^k := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ha (scale_antitone h (by omega)))
    _ = scale q A (j+(k+1)) * A^(k+1) := by ring
    _ ≤ _ := h1

theorem scale_jump (h : Room q A) {a i j : ℕ} (ha : a ≤ A) (hi : j < i) :
    a * scale q A i ≤ scale q A j := by
  simpa using shift h (k:=0) ha (show j+0+1 ≤ i by omega)

/-- Convert an aggregate mass `weight ≤ c*q*t`, where `t=scale q A 100`, into a count
of elements with weight at least `scale q A j`. -/
theorem count_big_items (h : Room q A) {c j i N : ℕ} (hc : 2*c ≤ A) (hij : i+j+1 ≤ 100)
    (hN : N * scale q A j ≤ c * q * scale q A 100) : N ≤ scale q A i := by
  have hbase := base_le_scaled h (show j ≤ 100 by omega)
  have hmul : N * scale q A j ≤ scale q A i * scale q A j := calc
    _ ≤ c * q * scale q A 100 := hN
    _ ≤ c * (2 * scale q A j * A^j) * scale q A 100 := by gcongr
    _ = (2*c * scale q A 100 * A^j) * scale q A j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (shift h hc hij)
  exact Nat.le_of_mul_le_mul_right hmul (scale_pos h (by omega))

theorem count_big_items_pow (h : Room q A) {c j i k N : ℕ} (hc : 2*c ≤ A)
    (hij : i+(j+k)+1 ≤ 100) (hN : N * scale q A j ≤ c * q * scale q A 100 * A^k) :
    N ≤ scale q A i := by
  have hbase := base_le_scaled h (show j ≤ 100 by omega)
  have hmul : N * scale q A j ≤ scale q A i * scale q A j := calc
    _ ≤ c * q * scale q A 100 * A^k := hN
    _ ≤ c * (2 * scale q A j * A^j) * scale q A 100 * A^k := by gcongr
    _ = (2*c * scale q A 100 * A^(j+k)) * scale q A j := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (shift h hc hij)
  exact Nat.le_of_mul_le_mul_right hmul (scale_pos h (by omega))

/-- Core vertices with excessive exterior degree are retained in the reduced problem. -/
theorem heavy_le (h : Room q A) {H m : ℕ} (hm : m ≤ q * scale q A 100)
    (hH : H * scale q A 20 ≤ m) : H ≤ scale q A 79 := by
  apply count_big_items (c:=1) (j:=20) h (by have := h.largeA; omega) (by norm_num)
  simpa using hH.trans hm

/-- Number of stick batches is negligible even at a much smaller scale than the core. -/
theorem bins_le (h : Room q A) {m : ℕ} (hm : m ≤ q * scale q A 100) :
    3 * scale q A 20 + m / scale q A 10 + 1 ≤ scale q A 18 := by
  have ha := h.largeA
  have hb : m / scale q A 10 ≤ scale q A 89 := by
    apply count_big_items (c:=1) (j:=10) h (by omega) (by norm_num)
    simpa using (Nat.div_mul_le_self m (scale q A 10)).trans hm
  have h89 := scale_antitone h (show 20 ≤ 89 by decide)
  have h20 := scale_pos h (show 20 ≤ 100 by decide)
  have hgap := scale_jump h (show 5 ≤ A by omega) (show 18 < 20 by decide)
  omega

/-- Both portal and stick requests may be charged separately, allowing up to twice the
number of cross edges plus one arbitrary request per exterior vertex. -/
theorem demands_le (h : Room q A) {M m : ℕ} (hm : m ≤ q * scale q A 100)
    (hM : M ≤ 2*m+q) : M ≤ 3*q*scale q A 100 := by
  have hp := scale_pos h (le_refl 100)
  have hq : q ≤ q * scale q A 100 := by simpa using Nat.mul_le_mul_left q hp
  nlinarith only [hM, hm, hq]

/-- Counting saturated vertices, even if each path of length `D` contributes charge
`4*(D+1)` and the demands include twice all exterior incidences plus `q` more. -/
theorem saturated_le (h : Room q A) {T M D m : ℕ} (hm : m ≤ q * scale q A 100)
    (hM : M ≤ 2*m+q) (hD : D ≤ A^3) (hT : T * scale q A 10 ≤ 4*M*(D+1)) :
    T ≤ scale q A 85 := by
  have hb := demands_le h hm hM
  have ha := h.largeA
  have hpow : 0 < A^3 := pow_pos (by omega) _
  have h1 : D+1 ≤ 2*A^3 := by omega
  apply count_big_items_pow (j:=10) (c:=24) (k:=3) h (by omega) (by decide)
  calc
    _ ≤ 4*M*(D+1) := hT
    _ ≤ 4*(3*q*scale q A 100) * (2*A^3) := by gcongr
    _ = _ := by ring

/-- Basic router margin, separated into the maximum number of omitted vertices, maximum
incident edge loss, and desired surviving expansion parameter. `F` includes heavy terminals,
saturated centers, all stick terminals and all earlier paths of the chosen batch. -/
theorem route_margin (h : Room q A) {H T D F E : ℕ} (hH : H ≤ scale q A 79)
    (hT : T ≤ scale q A 85) (hD : D ≤ A^3)
    (hF : F ≤ H + T + (scale q A 10+1)*(D+4) + 8)
    (hE : E ≤ 2*scale q A 10 + 2*scale q A 20 + 8) :
    4 * (F+E+scale q A 2) ≤ scale q A 1 := by
  have ha := h.largeA
  have hs := scale_pos h (show 10 ≤ 100 by decide)
  have hpow : 4 ≤ A^3 := by calc
    _ ≤ 32^3 := by decide
    _ ≤ _ := Nat.pow_le_pow_left (show 32 ≤ A by omega) _
  have h4 : (scale q A 10+1)*(D+4) ≤ 4*scale q A 10*A^3 := by
    calc
      _ ≤ (2*scale q A 10)*(2*A^3) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hB := shift h (show 4 ≤ A by omega) (show 6+3+1 ≤ 10 by decide)
  have hH' := scale_antitone h (show 6 ≤ 79 by decide)
  have hT' := scale_antitone h (show 6 ≤ 85 by decide)
  have hE' := scale_antitone h (show 6 ≤ 20 by decide)
  have hE'' := scale_antitone h (show 6 ≤ 10 by decide)
  have h6p : 8 ≤ scale q A 6 := by
    have h7p := scale_pos h (show 7 ≤ 100 by decide)
    have h67 := scale_jump h (show 8 ≤ A by omega) (show 6 < 7 by decide)
    omega
  have hgap := scale_jump h (show 32 ≤ A by omega) (show 2 < 6 by decide)
  have hgap' := scale_jump h (show 8 ≤ A by omega) (show 1 < 2 by decide)
  omega

/-- Residual min-degree and diameter used by the cut-expander routing oracle. -/
theorem short_len (h : Room q A) {len : ℕ} (hlen : len * scale q A 2 ≤ 3*q) :
    len ≤ A^3 := by
  have ha := h.largeA
  have hq := base_le_scaled h (show 2 ≤ 100 by decide)
  have hb : 6*A^2 ≤ A^3 := by
    rw [show A^3=A^2*A by ring, mul_comm 6]
    gcongr; omega
  apply le_trans _ hb
  apply Nat.le_of_mul_le_mul_right (c:=scale q A 2) ?_ (scale_pos h (show 2 ≤ 100 by decide))
  nlinarith

/-- Counting the number of original vertices retired after all heavy vertices and one portal
are retained. -/
theorem residual_shrink (h : Room q A) {n c H : ℕ} (hc : scale q A 1 ≤ c) (hcn : c ≤ q)
    (hh : H ≤ scale q A 79) (hn : n ≤ q-c+H+1) : n < q ∧ c ≤ 2*(q-n) := by
  have ha := h.largeA
  have hh' := scale_jump h (show 4 ≤ A by omega) (show 1 < 79 by decide)
  have hp := scale_pos h (show 79 ≤ 100 by decide)
  omega

/-- `q/A` with integer floors still implies the strong expanding bound `q ≤ (4*A)*s'`
after losing ≤ one half of the initial expansion capacity. -/
theorem relative_expansion (h : Room q A) {s' : ℕ} (hs : scale q A 1 ≤ 2*s') :
    q ≤ (4*A)*s' := by
  have hb := base_le_scaled h (show 1 ≤ 100 by decide)
  simp only [pow_one] at hb
  nlinarith

/-- After replacing `A` by `4*A`, there is still room to apply an expander theorem on a
core of cardinality `c ≥ q/A`. -/
theorem posterior_power {R c : ℕ} (ha : 4 ≤ A) (hq : A^(2*R+1) ≤ q)
    (hc : scale q A 1 ≤ c) : (4*A)^R ≤ c := by
  apply le_trans _ hc
  rw [scale_one, Nat.le_div_iff_mul_le (show 0 < A by omega)]
  apply le_trans _ hq
  calc
    (4*A)^R*A ≤ (A*A)^R*A := by gcongr
    _ = A^(2*R+1) := by rw [pow_add, pow_one, pow_mul]; ring

end Erdos184.DenseBudget
