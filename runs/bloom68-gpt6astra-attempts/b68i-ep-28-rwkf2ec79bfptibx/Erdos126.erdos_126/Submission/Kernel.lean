import Mathlib

/-!
# A cubic bound from signed ultrametric kernels

The positive-semidefinite energy estimate bounds every deep equivalence class.
A two-anchor cover then bounds the number of vertices by sixteen times the cube
of the number of kernels. All weights are absorbed in `K`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PolynomialBoundAudit

variable {V P : Type*} [Fintype V] [Fintype P]

def energy (M : V → V → ℝ) (u : V → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * M i j * u j

def normSq (u : V → ℝ) : ℝ := ∑ i, (u i) ^ 2

/-- The absolute-vector argument, with no spectral theorem. -/
theorem z_matrix_upper (G : V → V → ℝ) (W : ℝ)
    (hdiag : ∀ i, G i i = W)
    (hoff : ∀ i j, i ≠ j → G i j ≤ 0)
    (hpsd : ∀ u, 0 ≤ energy G u) (u : V → ℝ) :
    energy G u ≤ 2 * W * normSq u := by
  classical
  have hterm (i j : V) :
      u i * G i j * u j + |u i| * G i j * |u j| ≤
        if i = j then 2 * W * (u i) ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [hdiag]
      apply le_of_eq
      calc
        u i * W * u i + |u i| * W * |u i| =
            W * ((u i) ^ 2 + |u i| ^ 2) := by ring
        _ = 2 * W * (u i) ^ 2 := by rw [sq_abs]; ring
    · rw [if_neg hij]
      have hp : 0 ≤ u i * u j + |u i| * |u j| := by
        have h := neg_abs_le (u i * u j)
        rw [abs_mul] at h
        linarith
      calc
        u i * G i j * u j + |u i| * G i j * |u j| =
            G i j * (u i * u j + |u i| * |u j|) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) hp
  have hs : energy G u + energy G (fun i => |u i|) ≤ 2 * W * normSq u := by
    calc
      energy G u + energy G (fun i => |u i|) =
          ∑ i, ∑ j, (u i * G i j * u j + |u i| * G i j * |u j|) := by
        simp [energy, Finset.sum_add_distrib]
      _ ≤ ∑ i, ∑ j, if i = j then 2 * W * (u i) ^ 2 else 0 := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = 2 * W * normSq u := by simp [normSq, Finset.mul_sum]
  have h := hpsd (fun i => |u i|)
  linarith

def signed (d : V → ℝ) (K : V → V → ℝ) : V → V → ℝ :=
  fun i j => d i * d j * K i j

def total (d : P → V → ℝ) (K : P → V → V → ℝ) : V → V → ℝ :=
  fun i j => ∑ p, signed (d p) (K p) i j

/-- A partition-incidence matrix is PSD, even when its labels range over an infinite type. -/
theorem partition_gram_nonneg {B : Type*} [DecidableEq B] (label : V → B) (u : V → ℝ) :
    0 ≤ energy (fun i j => if label i = label j then 1 else 0) u := by
  have hm := (Matrix.PosSemidef.one (n := B) (R := ℝ)).submatrix label
  have h := hm.dotProduct_mulVec_nonneg u
  simpa [energy, Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply,
    Finset.mul_sum, mul_assoc] using h

lemma energy_signed (d : V → ℝ) (K : V → V → ℝ) (u : V → ℝ) :
    energy (signed d K) u = energy K (fun i => d i * u i) := by
  unfold energy signed
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The coherent sign change of a partition-incidence matrix is PSD. -/
theorem signed_partition_gram_nonneg {B : Type*} [DecidableEq B]
    (label : V → B) (d u : V → ℝ) :
    0 ≤ energy (signed d (fun i j => if label i = label j then 1 else 0)) u := by
  rw [energy_signed]
  exact partition_gram_nonneg label _

lemma energy_total (d : P → V → ℝ) (K : P → V → V → ℝ) (u : V → ℝ) :
    energy (total d K) u = ∑ p, energy (signed (d p) (K p)) u := by
  simp only [energy, total, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ p, ∑ j, u i * signed (d p) (K p) i j * u j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

lemma energy_conjugate (d : V → ℝ) (K : V → V → ℝ)
    (hd : ∀ i, (d i) ^ 2 = 1) (u : V → ℝ) :
    energy (signed d K) (fun i => d i * u i) = energy K u := by
  unfold energy signed
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    d i * u i * (d i * d j * K i j) * (d j * u j) =
        (d i) ^ 2 * (d j) ^ 2 * (u i * K i j * u j) := by ring
    _ = u i * K i j * u j := by rw [hd i, hd j]; ring

lemma normSq_conjugate (d : V → ℝ) (hd : ∀ i, (d i) ^ 2 = 1) (u : V → ℝ) :
    normSq (fun i => d i * u i) = normSq u := by
  simp [normSq, mul_pow, hd]

/-- Each unsigned local factor inherits the global 2W energy bound. -/
theorem local_energy_upper (d : P → V → ℝ) (K : P → V → V → ℝ)
    (hd : ∀ p i, (d p i) ^ 2 = 1)
    (hpsd : ∀ p u, 0 ≤ energy (signed (d p) (K p)) u)
    (W : ℝ) (hdiag : ∀ i, total d K i i = W)
    (hoff : ∀ i j, i ≠ j → total d K i j ≤ 0) (p : P) (u : V → ℝ) :
    energy (K p) u ≤ 2 * W * normSq u := by
  classical
  have hg : ∀ v, 0 ≤ energy (total d K) v := by
    intro v
    rw [energy_total]
    exact Finset.sum_nonneg fun q _ => hpsd q v
  have hle (v : V → ℝ) : energy (signed (d p) (K p)) v ≤ energy (total d K) v := by
    rw [energy_total]
    exact Finset.single_le_sum (fun q _ => hpsd q v) (Finset.mem_univ p)
  calc
    energy (K p) u = energy (signed (d p) (K p)) (fun i => d p i * u i) :=
      (energy_conjugate (d p) (K p) (hd p) u).symm
    _ ≤ energy (total d K) (fun i => d p i * u i) := hle _
    _ ≤ 2 * W * normSq (fun i => d p i * u i) :=
      z_matrix_upper (total d K) W hdiag hoff hg _
    _ = 2 * W * normSq u := by rw [normSq_conjugate (d p) (hd p) u]

noncomputable def deepClass (K : V → V → ℝ) (x : V) (t : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => t ≤ K x z)

lemma mem_deepClass (K : V → V → ℝ) (x z : V) (t : ℝ) :
    z ∈ deepClass K x t ↔ t ≤ K x z := by
  classical
  simp [deepClass]

lemma indicator_energy [DecidableEq V] (K : V → V → ℝ) (C : Finset V) :
    energy K (fun i => if i ∈ C then 1 else 0) = ∑ i ∈ C, ∑ j ∈ C, K i j := by
  classical
  simp [energy, ite_mul, mul_ite]

lemma indicator_normSq [DecidableEq V] (C : Finset V) :
    normSq (fun i => if i ∈ C then 1 else 0) = (C.card : ℝ) := by
  classical
  simp [normSq]

/-- Laminar superlevels, not arbitrary nonnegative PSD factors, give this bound. -/
theorem deepClass_bound (K : V → V → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (henergy : ∀ u, energy K u ≤ 2 * W * normSq u)
    (htrans : ∀ x i j, min (K x i) (K x j) ≤ K i j)
    (x : V) (t : ℝ) :
    t * ((deepClass K x t).card : ℝ) ≤ 2 * W := by
  classical
  let C := deepClass K x t
  have hentry : ∀ i ∈ C, ∀ j ∈ C, t ≤ K i j := by
    intro i hi j hj
    apply le_trans _ (htrans x i j)
    exact le_min ((mem_deepClass K x i t).mp hi) ((mem_deepClass K x j t).mp hj)
  have hlow : (C.card : ℝ) * ((C.card : ℝ) * t) ≤ ∑ i ∈ C, ∑ j ∈ C, K i j := by
    calc
      (C.card : ℝ) * ((C.card : ℝ) * t) = ∑ i ∈ C, ∑ j ∈ C, t := by simp
      _ ≤ ∑ i ∈ C, ∑ j ∈ C, K i j := by
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hentry i hi j hj
  have hu := henergy (fun i => if i ∈ C then 1 else 0)
  rw [indicator_energy, indicator_normSq] at hu
  by_cases hc : C.card = 0
  · change t * (C.card : ℝ) ≤ 2 * W
    simp [hc, hW]
  · have hcpos : 0 < (C.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
    change t * (C.card : ℝ) ≤ 2 * W
    apply (mul_le_mul_iff_right₀ hcpos).mp
    nlinarith

/-- The complete two-anchor cover: a quasi-triangle replaces all uses of CND. -/
theorem cubic_of_local_energy
    (K : P → V → V → ℝ) (L : V → V → ℝ) (W H : ℝ)
    (hs : 0 < Fintype.card P) (hH : 0 < H) (hW : 0 ≤ W)
    (hbudget : W ≤ (Fintype.card P : ℝ) * H)
    (henergy : ∀ p u, energy (K p) u ≤ 2 * W * normSq u)
    (htrans : ∀ p x i j, min (K p x i) (K p x j) ≤ K p i j)
    (hdom : ∀ i j, L i j ≤ ∑ p, K p i j)
    (x y : V) (hmax : L x y = H)
    (htri : ∀ z, L x y ≤ 2 * (L x z + L y z)) :
    Fintype.card V ≤ 16 * (Fintype.card P) ^ 3 := by
  classical
  let s : ℝ := Fintype.card P
  let t : ℝ := H / (4 * s)
  have hspos : 0 < s := by dsimp [s]; exact_mod_cast hs
  have htpos : 0 < t := div_pos hH (by positivity)
  have hts : s * t = H / 4 := by dsimp [t]; field_simp
  have htbound : t * (8 * s ^ 2) = 2 * s * H := by
    dsimp [t]
    field_simp
    ring
  have hclass (p : P) (a : V) : (deepClass (K p) a t).card ≤ 8 * (Fintype.card P) ^ 2 := by
    have hb := deepClass_bound (K p) W hW (henergy p) (htrans p) a t
    have hb' : ((deepClass (K p) a t).card : ℝ) ≤ 8 * s ^ 2 := by
      apply (mul_le_mul_iff_right₀ htpos).mp
      rw [htbound]
      nlinarith [hbudget]
    dsimp [s] at hb'
    exact_mod_cast hb'
  have witness (a z : V) (ha : H / 4 ≤ L a z) : ∃ p, t ≤ K p a z := by
    by_contra! hn
    have hne : (Finset.univ : Finset P).Nonempty := by
      exact Finset.card_pos.mp (by simpa using hs)
    have hlt : ∑ p, K p a z < ∑ _p : P, t :=
      Finset.sum_lt_sum_of_nonempty hne (fun p _ => hn p)
    have heq : (∑ _p : P, t) = H / 4 := by simpa [s] using hts
    rw [heq] at hlt
    linarith [hdom a z]
  have hcover : (Finset.univ : Finset V) ⊆
      Finset.univ.biUnion (fun p => deepClass (K p) x t ∪ deepClass (K p) y t) := by
    intro z _
    have hf : H / 4 ≤ L x z ∨ H / 4 ≤ L y z := by
      have h := htri z
      rw [hmax] at h
      by_contra! hn
      linarith
    rcases hf with hx | hy
    · obtain ⟨p, hp⟩ := witness x z hx
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_union_left _ ((mem_deepClass (K p) x z t).mpr hp)⟩
    · obtain ⟨p, hp⟩ := witness y z hy
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_union_right _ ((mem_deepClass (K p) y z t).mpr hp)⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ ≤ (Finset.univ.biUnion
        (fun p => deepClass (K p) x t ∪ deepClass (K p) y t)).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset P).card * (16 * (Fintype.card P) ^ 2) := by
      apply Finset.card_biUnion_le_card_mul
      intro p _
      have hu := Finset.card_union_le (deepClass (K p) x t) (deepClass (K p) y t)
      have hx := hclass p x
      have hy := hclass p y
      omega
    _ = 16 * (Fintype.card P) ^ 3 := by simp; ring

/-- Kernel-checked abstract signed-laminar closure; arithmetic inputs are explicit hypotheses. -/
theorem signed_laminar_cubic
    (d : P → V → ℝ) (K : P → V → V → ℝ) (L : V → V → ℝ) (W H : ℝ)
    (hs : 0 < Fintype.card P) (hH : 0 < H) (hW : 0 ≤ W)
    (hd : ∀ p i, (d p i) ^ 2 = 1)
    (hpsd : ∀ p u, 0 ≤ energy (signed (d p) (K p)) u)
    (hdiag : ∀ i, total d K i i = W)
    (hoff : ∀ i j, i ≠ j → total d K i j ≤ 0)
    (hbudget : W ≤ (Fintype.card P : ℝ) * H)
    (htrans : ∀ p x i j, min (K p x i) (K p x j) ≤ K p i j)
    (hdom : ∀ i j, L i j ≤ ∑ p, K p i j)
    (x y : V) (hmax : L x y = H)
    (htri : ∀ z, L x y ≤ 2 * (L x z + L y z)) :
    Fintype.card V ≤ 16 * (Fintype.card P) ^ 3 := by
  apply cubic_of_local_energy K L W H hs hH hW hbudget
    (fun p u => local_energy_upper d K hd hpsd W hdiag hoff p u)
    htrans hdom x y hmax htri

end PolynomialBoundAudit
