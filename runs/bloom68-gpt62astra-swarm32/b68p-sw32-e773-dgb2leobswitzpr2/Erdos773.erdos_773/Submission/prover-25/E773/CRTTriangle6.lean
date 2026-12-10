import Submission.E773.Defs

/-! # The counting-measure CRT triangle inequality

Three pairwise coprime moduli give three independent coordinates. A function on a
product of two of the moduli reads just two coordinates. Two Cauchy–Schwarz
inequalities, with no normalization factors, control the product of three such
functions by their three `ℓ²` norms.
-/

namespace E773.CRTTriangle6

open Finset
open scoped BigOperators

noncomputable section

/-- Triangle Cauchy–Schwarz for three arrays, each missing one coordinate.
Only the last array needs to be nonnegative to multiply the first Cauchy bound. -/
theorem triangle {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (F : Y × Z → ℝ) (G : X × Z → ℝ) (K : X × Y → ℝ) (hK : ∀ p, 0 ≤ K p) :
    (∑ p : (X × Y) × Z, F (p.1.2, p.2) * G (p.1.1, p.2) * K p.1) ≤
      √(∑ p, F p ^ 2) * √(∑ p, G p ^ 2) * √(∑ p, K p ^ 2) := by
  classical
  let f2 (y : Y) := ∑ z : Z, F (y,z) ^ 2
  let g2 (x : X) := ∑ z : Z, G (x,z) ^ 2
  have hf y : 0 ≤ f2 y := sum_nonneg fun _ _ => sq_nonneg _
  have hg x : 0 ≤ g2 x := sum_nonneg fun _ _ => sq_nonneg _
  let B (p : X × Y) := √(f2 p.2) * √(g2 p.1)
  have hB : (∑ p, B p ^ 2) = (∑ p, F p ^ 2) * (∑ p, G p ^ 2) := by
    simp only [B, mul_pow, Real.sq_sqrt (hf _), Real.sq_sqrt (hg _), Fintype.sum_prod_type]
    simp_rw [← sum_mul]
    rw [← mul_sum]
  calc
    _ = ∑ p : X × Y, (∑ z : Z, F (p.2,z) * G (p.1,z)) * K p := by
      rw [Fintype.sum_prod_type]; simp_rw [sum_mul]
    _ ≤ ∑ p, B p * K p := sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (Real.sum_mul_le_sqrt_mul_sqrt univ (fun z => F (p.2,z)) (fun z => G (p.1,z))) (hK p)
    _ ≤ √(∑ p, B p ^ 2) * √(∑ p, K p ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt univ B K
    _ = _ := by rw [hB, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]

private theorem sum_range_equiv {n : ℕ} [NeZero n] {R M : Type*} [Semiring R] [Fintype R]
    [AddCommMonoid M] (e : ZMod n ≃+* R) (f : R → M) :
    ∑ i ∈ range n, f i = ∑ r, f r := by
  calc
    _ = ∑ x : ZMod n, f (e x) := by
      refine sum_nbij' (fun i : ℕ => (i : ZMod n)) ZMod.val (by simp) ?_ ?_ ?_ ?_
      · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
      · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
      · exact fun x _ => ZMod.natCast_zmod_val x
      · intro i _; rw [map_natCast]
    _ = _ := e.toEquiv.sum_comp f

/-- Recover a pair-modulus residue from its two coordinates. -/
private def pairVal {m n : ℕ} (h : m.Coprime n) (p : ZMod m × ZMod n) : ℕ :=
  ((ZMod.chineseRemainder h).symm p).val

private lemma pairVal_natCast {m n : ℕ} (h : m.Coprime n) (i : ℕ) :
    pairVal h ((i : ZMod m), (i : ZMod n)) = i % (m * n) := by
  change ((ZMod.chineseRemainder h).symm (i : ZMod m × ZMod n)).val = _
  rw [map_natCast, ZMod.val_natCast]

private lemma sum_pairVal_sq {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (A : ℕ → ℝ) :
    (∑ p, A (pairVal h p) ^ 2) = ∑ i ∈ range (m * n), A i ^ 2 := by
  rw [← sum_range_equiv (ZMod.chineseRemainder h)]
  refine sum_congr rfl fun i hi => ?_
  change A (pairVal h ((i : ZMod m), (i : ZMod n))) ^ 2 = A i ^ 2
  rw [pairVal_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]

variable {D U V : ℕ}

/-- The exact CRT inequality (4) for the literal natural residue indices. -/
theorem sum_mod_triangle_of_nonneg_right (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : D.Coprime U) (hDV : D.Coprime V) (hUV : U.Coprime V)
    (A₁ A₂ A₃ : ℕ → ℝ) (h₃ : ∀ v, 0 ≤ A₃ v) :
    (∑ s ∈ range (D * U * V), A₁ (s % (U * V)) * A₂ (s % (D * V)) * A₃ (s % (D * U))) ≤
      √(∑ v ∈ range (U * V), A₁ v ^ 2) * √(∑ v ∈ range (D * V), A₂ v ^ 2) *
        √(∑ v ∈ range (D * U), A₃ v ^ 2) := by
  let : NeZero D := ⟨hD.ne'⟩
  let : NeZero U := ⟨hU.ne'⟩
  let : NeZero V := ⟨hV.ne'⟩
  let e : ZMod (D * U * V) ≃+* (ZMod D × ZMod U) × ZMod V :=
    (ZMod.chineseRemainder (hDV.mul_left hUV)).trans
      ((ZMod.chineseRemainder hDU).prodCongr (RingEquiv.refl _))
  have ht := triangle (fun p => A₁ (pairVal hUV p)) (fun p => A₂ (pairVal hDV p))
    (fun p => A₃ (pairVal hDU p)) (fun p => h₃ _)
  rw [← sum_range_equiv e, sum_pairVal_sq hUV, sum_pairVal_sq hDV, sum_pairVal_sq hDU] at ht
  have last (i : ℕ) : pairVal hDU (i : ZMod D × ZMod U) = i % (D * U) := pairVal_natCast hDU i
  simpa only [Prod.fst_natCast, Prod.snd_natCast, pairVal_natCast, last] using ht

/-- Signed real form. In particular one may truncate any array independently,
without having to prove a sign or support hypothesis. -/
theorem abs_sum_mod_triangle (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : D.Coprime U) (hDV : D.Coprime V) (hUV : U.Coprime V) (A₁ A₂ A₃ : ℕ → ℝ) :
    |∑ s ∈ range (D * U * V), A₁ (s % (U * V)) * A₂ (s % (D * V)) * A₃ (s % (D * U))| ≤
      √(∑ v ∈ range (U * V), A₁ v ^ 2) * √(∑ v ∈ range (D * V), A₂ v ^ 2) *
        √(∑ v ∈ range (D * U), A₃ v ^ 2) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, sq_abs] using sum_mod_triangle_of_nonneg_right hD hU hV hDU hDV hUV
    (fun i => |A₁ i|) (fun i => |A₂ i|) (fun i => |A₃ i|) (fun i => abs_nonneg _)

/-- Formula (4), in counting measure. There are no sign, boundedness or support
conditions on the three real arrays. -/
theorem sum_mod_triangle (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : D.Coprime U) (hDV : D.Coprime V) (hUV : U.Coprime V) (A₁ A₂ A₃ : ℕ → ℝ) :
    (∑ s ∈ range (D * U * V), A₁ (s % (U * V)) * A₂ (s % (D * V)) * A₃ (s % (D * U))) ≤
      √(∑ v ∈ range (U * V), A₁ v ^ 2) * √(∑ v ∈ range (D * V), A₂ v ^ 2) *
        √(∑ v ∈ range (D * U), A₃ v ^ 2) :=
  (le_abs_self _).trans (abs_sum_mod_triangle hD hU hV hDU hDV hUV A₁ A₂ A₃)

/-- Unique base and branch labels for a representative in the complete `P*H` grid. -/
theorem split_unique {P H l : ℕ} (hP : 0 < P) (hl : l < P * H) :
    ∃! t : ℕ × ℕ, t.1 < P ∧ t.2 < H ∧ l = t.1 + P * t.2 := by
  refine ⟨(l % P, l / P), ⟨Nat.mod_lt _ hP, Nat.div_lt_of_lt_mul hl, (Nat.mod_add_div _ _).symm⟩, ?_⟩
  rintro ⟨b,s⟩ ⟨hb, _, he⟩
  obtain ⟨hs', hb'⟩ := (Nat.div_mod_unique hP).mpr ⟨he.symm, hb⟩
  exact Prod.ext hb'.symm hs'.symm

/-- A slot of modulus `P*m` sees just `s % m`, in addition to the common base `b`. -/
theorem split_mod {P b : ℕ} (hb : b < P) (s m : ℕ) :
    (b + P * s) % (P * m) = b + P * (s % m) := by
  rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega),
    Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, Nat.zero_add]

/-- Sum over the complete grid, with the common base on the outside. No nonzero
hypotheses are needed for the empty-grid cases. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (P H : ℕ) (f : ℕ → M) :
    ∑ l ∈ range (P * H), f l = ∑ b ∈ range P, ∑ s ∈ range H, f (b + P * s) := by
  calc
    _ = ∑ w : Fin (H*P), f w := by rw [Fin.sum_univ_eq_sum_range, Nat.mul_comm H P]
    _ = ∑ t : Fin H × Fin P, f (finProdFinEquiv t) :=
      (finProdFinEquiv.sum_comp (fun w : Fin (H*P) => f w)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type_right,
        ← Fin.sum_univ_eq_sum_range (fun b => ∑ s ∈ range H, f (b + P*s)) P]
      exact sum_congr rfl fun b _ => Fin.sum_univ_eq_sum_range (fun s => f (b + P*s)) H

/-- The unnormalized packet norm on base `b`. -/
def packetL2 (P m b : ℕ) (A : ℕ → ℝ) : ℝ := √(∑ v ∈ range m, A (b + P * v) ^ 2)

/-- Squaring the packet norm recovers the actual counting-measure packet mass. -/
theorem packetL2_sq (P m b : ℕ) (A : ℕ → ℝ) :
    packetL2 P m b A ^ 2 = ∑ v ∈ range m, A (b + P*v) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The sum of the packet masses is exactly the mass on the smaller complete grid
(the input for ordinary single-grid Parseval). -/
theorem sum_packetL2_sq (P m : ℕ) (A : ℕ → ℝ) :
    (∑ b ∈ range P, packetL2 P m b A ^ 2) = ∑ j ∈ range (P*m), A j ^ 2 := by
  simp_rw [packetL2_sq]
  exact (sum_split P m (fun j => A j ^ 2)).symm

/-- Fixed-base triangle bound for slots reading the original global modular labels. -/
theorem branch_triangle {P b : ℕ} (hb : b < P) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : D.Coprime U) (hDV : D.Coprime V) (hUV : U.Coprime V) (A₁ A₂ A₃ : ℕ → ℝ) :
    (∑ s ∈ range (D * U * V), A₁ ((b + P*s) % (P*(U*V))) * A₂ ((b + P*s) % (P*(D*V))) *
      A₃ ((b + P*s) % (P*(D*U)))) ≤
      packetL2 P (U*V) b A₁ * packetL2 P (D*V) b A₂ * packetL2 P (D*U) b A₃ := by
  simp_rw [split_mod hb]
  exact sum_mod_triangle hD hU hV hDU hDV hUV
    (fun i => A₁ (b + P*i)) (fun i => A₂ (b + P*i)) (fun i => A₃ (b + P*i))

/-- All-base triangle bound: no factor of `P`, `D`, `U` or `V` is lost. The slot
arrays may already have any unwanted entries replaced by zero. -/
theorem packet_triangle (P : ℕ) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : D.Coprime U) (hDV : D.Coprime V) (hUV : U.Coprime V) (A₁ A₂ A₃ : ℕ → ℝ) :
    (∑ l ∈ range (P*(D*U*V)), A₁ (l % (P*(U*V))) * A₂ (l % (P*(D*V))) *
      A₃ (l % (P*(D*U)))) ≤ ∑ b ∈ range P,
        packetL2 P (U*V) b A₁ * packetL2 P (D*V) b A₂ * packetL2 P (D*U) b A₃ := by
  rw [sum_split]
  exact sum_le_sum fun b hb => branch_triangle (mem_range.mp hb) hD hU hV hDU hDV hUV A₁ A₂ A₃

/-- The class of `j/q` on the unit circle. This is definitionally the grid point
used in `E773.W` applications. -/
abbrev gridPoint (q j : ℕ) : T := (((j : ℝ) / q : ℝ) : T)

/-- The grid is periodic in the literal natural index. -/
theorem gridPoint_mod {q : ℕ} (hq : 0 < q) (j : ℕ) : gridPoint q (j % q) = gridPoint q j := by
  let : NeZero q := ⟨hq.ne'⟩
  simp only [gridPoint, ← ZMod.toAddCircle_natCast, ZMod.natCast_mod]

/-- Multiplying a common grid frequency by the slot stride leaves precisely the
smaller grid with its natural modulus. -/
theorem gridPoint_stride {c m Q : ℕ} (hc : 0 < c) (hm : 0 < m) (hQ : Q = c*m) (j : ℕ) :
    (c : ℤ) • gridPoint Q j = gridPoint m (j % m) := by
  subst Q
  rw [gridPoint_mod hm, ← AddCircle.coe_zsmul]
  apply congrArg (fun x : ℝ => (x : T))
  simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

/-- Packet norm for an arbitrary (possibly truncated) circle function. -/
def gridPacketL2 (P m b : ℕ) (A : T → ℝ) : ℝ :=
  packetL2 P m b (fun j => A (gridPoint (P*m) j))

/-- The compatible-branch bound directly on one common circle grid. Slot functions
can incorporate frequency signs, Wigner norms, and arbitrary slotwise masks. -/
theorem grid_triangle {P : ℕ} (hP : 0 < P) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : D.Coprime U) (hDV : D.Coprime V) (hUV : U.Coprime V) (F G K : T → ℝ) :
    (∑ j ∈ range (P*(D*U*V)), F ((D : ℤ) • gridPoint (P*(D*U*V)) j) *
      G ((U : ℤ) • gridPoint (P*(D*U*V)) j) * K ((V : ℤ) • gridPoint (P*(D*U*V)) j)) ≤
      ∑ b ∈ range P, gridPacketL2 P (U*V) b F * gridPacketL2 P (D*V) b G *
        gridPacketL2 P (D*U) b K := by
  have step (c m : ℕ) (hc : 0 < c) (hm : 0 < m) (h : D*U*V = c*m) (j : ℕ) :
      (c : ℤ) • gridPoint (P*(D*U*V)) j = gridPoint (P*m) (j % (P*m)) :=
    gridPoint_stride hc (Nat.mul_pos hP hm) (by rw [h]; ac_rfl) j
  simp_rw [step D (U*V) hD (Nat.mul_pos hU hV) (by ac_rfl),
    step U (D*V) hU (Nat.mul_pos hD hV) (by ac_rfl),
    step V (D*U) hV (Nat.mul_pos hD hU) (by ac_rfl)]
  exact packet_triangle P hD hU hV hDU hDV hUV (fun j => F (gridPoint (P*(U*V)) j))
    (fun j => G (gridPoint (P*(D*V)) j)) (fun j => K (gridPoint (P*(D*U)) j))

open Classical in
/-- Remove any specified entries in each of the three slots. The left side is the
actual filtered set of compatible branches, not an independent triple of labels. -/
theorem grid_triangle_filter {P : ℕ} (hP : 0 < P) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : D.Coprime U) (hDV : D.Coprime V) (hUV : U.Coprime V) (F G K : T → ℝ)
    (pF pG pK : T → Prop) :
    (∑ j ∈ (range (P*(D*U*V))).filter (fun j => pF ((D : ℤ) • gridPoint (P*(D*U*V)) j) ∧
      pG ((U : ℤ) • gridPoint (P*(D*U*V)) j) ∧ pK ((V : ℤ) • gridPoint (P*(D*U*V)) j)),
        F ((D : ℤ) • gridPoint (P*(D*U*V)) j) * G ((U : ℤ) • gridPoint (P*(D*U*V)) j) *
          K ((V : ℤ) • gridPoint (P*(D*U*V)) j)) ≤ ∑ b ∈ range P,
      gridPacketL2 P (U*V) b (fun t => if pF t then F t else 0) *
      gridPacketL2 P (D*V) b (fun t => if pG t then G t else 0) *
      gridPacketL2 P (D*U) b (fun t => if pK t then K t else 0) := by
  classical
  refine le_trans (le_of_eq ?_) (grid_triangle hP hD hU hV hDU hDV hUV
    (fun t => if pF t then F t else 0) (fun t => if pG t then G t else 0)
    (fun t => if pK t then K t else 0))
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  generalize pF ((D : ℤ) • gridPoint (P*(D*U*V)) j) = a
  generalize pG ((U : ℤ) • gridPoint (P*(D*U*V)) j) = b
  generalize pK ((V : ℤ) • gridPoint (P*(D*U*V)) j) = c
  by_cases a <;> by_cases b <;> by_cases c <;> simp [*]

/-- Actual Wigner triple on the `P*H` grid, with all three frequency signs explicit.
Use `(1,-1,-1)` or `(1,1,1)` as appropriate. Nothing here takes `abs` inside `W`.
For truncated Wigner magnitudes, `grid_triangle_filter` works on the filtered sum itself. -/
theorem W_packet_triangle {P : ℕ} (hP : 0 < P) (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hDU : D.Coprime U) (hDV : D.Coprime V) (hUV : U.Coprime V) (N : ℕ)
    (f₁ f₂ f₃ : RF) (k σ₁ σ₂ σ₃ : ℤ) :
    (∑ j ∈ range (P*(D*U*V)),
      ‖W N f₁ (D*k) ((σ₁*D) • gridPoint (P*(D*U*V)) j)‖ *
      ‖W N f₂ (U*k) ((σ₂*U) • gridPoint (P*(D*U*V)) j)‖ *
      ‖W N f₃ (V*k) ((σ₃*V) • gridPoint (P*(D*U*V)) j)‖) ≤
      ∑ b ∈ range P, gridPacketL2 P (U*V) b (fun t => ‖W N f₁ (D*k) (σ₁ • t)‖) *
        gridPacketL2 P (D*V) b (fun t => ‖W N f₂ (U*k) (σ₂ • t)‖) *
        gridPacketL2 P (D*U) b (fun t => ‖W N f₃ (V*k) (σ₃ • t)‖) := by
  simp_rw [mul_zsmul]
  exact grid_triangle hP hD hU hV hDU hDV hUV
    (fun t => ‖W N f₁ (D*k) (σ₁ • t)‖) (fun t => ‖W N f₂ (U*k) (σ₂ • t)‖)
    (fun t => ‖W N f₃ (V*k) (σ₃ • t)‖)

end
end E773.CRTTriangle6
