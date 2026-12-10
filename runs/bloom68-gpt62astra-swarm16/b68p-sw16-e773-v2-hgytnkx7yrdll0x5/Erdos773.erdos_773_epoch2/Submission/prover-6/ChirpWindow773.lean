import Submission.PeriodicMask773

/-! # Compact-box extension of a finite ordinary chirp model

The input lives on the **positive** roots indexed by `Fin N` in `Bias.atom`.
We extend the atoms as ordinary real even functions, then multiply by the
periodic finite Fourier mask. Only the mask wraps, never the quadratic phase.
All parameters in the complex chirps below are in radians.
-/

namespace Erdos773.ChirpWindow
noncomputable section
open Finset

/-- One coefficient times an ordinary chirp with **no constant phase**. -/
structure Chirp where
  coeff : ℂ
  A : ℝ
  B : ℝ

def Chirp.eval (t : Chirp) (x : ℤ) : ℂ := t.coeff * Bias.phase (t.A * (x:ℝ)^2 + t.B*x)

variable {ι : Type*}

def synth [Fintype ι] (g : ι → Chirp) (x : ℤ) : ℂ := ∑ i, (g i).eval x

def variation [Fintype ι] (g : ι → Chirp) : ℝ := ∑ i, ‖(g i).coeff‖

theorem norm_synth_le [Fintype ι] (g : ι → Chirp) (x : ℤ) : ‖synth g x‖ ≤ variation g := by
  simpa [synth, variation, Chirp.eval, norm_mul] using norm_sum_le univ (fun i ↦ (g i).eval x)

/-- Modulation by one Fourier mode shifts only the linear radian coefficient. -/
def modulate (N K : ℕ) (k : ZMod (period K)) (t : Chirp) : Chirp :=
  ⟨maskCoeff N K k * t.coeff, t.A, freq k + t.B⟩

theorem modulate_eval (N K : ℕ) (k : ZMod (period K)) (t : Chirp) (x : ℤ) :
    (modulate N K k t).eval x = (maskCoeff N K k * Bias.phase (freq k*x)) * t.eval x := by
  have h : t.A * (x:ℝ)^2 + (freq k + t.B)*x = freq k*x + (t.A * x^2 + t.B*x) := by ring
  simp only [modulate, Chirp.eval, h, Bias.phase_add]; ring

/-- Multiply an arbitrary finite ordinary chirp sum by the periodic mask. -/
def windowed (N K : ℕ) (g : ι → Chirp) (j : ZMod (period K) × ι) : Chirp :=
  modulate N K j.1 (g j.2)

theorem synth_windowed [Fintype ι] (N K : ℕ) (g : ι → Chirp) (x : ℤ) :
    synth (windowed N K g) x = mask N K x * synth g x := by
  simp only [synth, Fintype.sum_prod_type, windowed, modulate_eval, ← mul_sum, ← sum_mul,
    mask_expansion]

theorem variation_windowed [Fintype ι] (N K : ℕ) (g : ι → Chirp) :
    variation (windowed N K g) = (∑ k, ‖maskCoeff N K k‖) * variation g := by
  simp only [variation, Fintype.sum_prod_type, windowed, modulate, norm_mul, ← mul_sum, ← sum_mul]

/-- A weighted term `weight * cos(a n²+c) * cos(b n)` of the real even dictionary. -/
structure Atom where
  weight : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

/-- Finite input word at `n=i.val+1`, using precisely the f152 dictionary. -/
def profile [Fintype ι] (N : ℕ) (t : ι → Atom) (i : Fin N) : ℝ :=
  ∑ j, (t j).weight * Bias.atom (t j).a (t j).b (t j).c i

def Atom.value (t : Atom) (x : ℤ) : ℝ :=
  t.weight * (Real.cos (t.a*(x:ℝ)^2 + t.c) * Real.cos (t.b*x))

def realTrace [Fintype ι] (t : ι → Atom) (x : ℤ) : ℝ := ∑ j, (t j).value x

@[simp] theorem realTrace_neg [Fintype ι] (t : ι → Atom) (x : ℤ) :
    realTrace t (-x) = realTrace t x := by simp [realTrace, Atom.value]

theorem realTrace_rootInt [Fintype ι] {N : ℕ} (t : ι → Atom) (i : Fin N) :
    realTrace t (Bias.rootInt i) = profile N t i := by
  simp [realTrace, Bias.rootInt, profile, Bias.atom, Atom.value]

private def signed (s : Bool) (v : ℝ) := if s then v else -v

/-- The four terms from multiplying two cosine expansions; the phase of the
constant is in the coefficient, and each term pays just one quarter of the weight. -/
def Atom.split (t : Atom) (s u : Bool) : Chirp :=
  ⟨(t.weight : ℂ) / 4 * Bias.phase (signed s t.c), signed s t.a, signed u t.b⟩

private theorem signed_cos (v : ℝ) : ∑ s : Bool, Bias.phase (signed s v) = 2 * (Real.cos v : ℂ) := by
  simpa [Fintype.sum_bool, signed] using Complex.add_conj (Bias.phase v)

private theorem split_eval (t : Atom) (s u : Bool) (x : ℤ) :
    (t.split s u).eval x = (t.weight : ℂ) / 4 *
      (Bias.phase (signed s (t.a*(x:ℝ)^2 + t.c)) * Bias.phase (signed u (t.b*x))) := by
  have hq : signed s (t.a*(x:ℝ)^2 + t.c) = signed s t.c + signed s t.a*x^2 := by
    cases s <;> simp [signed, add_comm]
  have hl : signed u (t.b*(x:ℝ)) = signed u t.b*x := by cases u <;> simp [signed]
  simp only [Atom.split, Chirp.eval, hq, hl, Bias.phase_add]; ring

theorem Atom.sum_split_eval (t : Atom) (x : ℤ) :
    ∑ s : Bool, ∑ u : Bool, (t.split s u).eval x = (t.value x : ℂ) := by
  simp_rw [split_eval, ← mul_sum, signed_cos, ← sum_mul, signed_cos]
  unfold Atom.value; push_cast; ring

theorem Atom.norm_split_coeff (t : Atom) (s u : Bool) : ‖(t.split s u).coeff‖ = |t.weight| / 4 := by
  simp [Atom.split, Real.norm_eq_abs]

/-- `ZMod P` labels mask modes, `ι` labels the input, and the booleans label cosine signs. -/
abbrev Mode (ι : Type*) (K : ℕ) := ZMod (period K) × ι × Bool × Bool

def extension (N K : ℕ) (t : ι → Atom) : Mode ι K → Chirp :=
  windowed N K (fun j : ι × Bool × Bool ↦ (t j.1).split j.2.1 j.2.2)

/-- Global identity on **all integers**; only the cutoff repeats. -/
theorem synth_extension [Fintype ι] (N K : ℕ) (t : ι → Atom) (x : ℤ) :
    synth (extension N K t) x = mask N K x * (realTrace t x : ℂ) := by
  rw [extension, synth_windowed]
  simp only [synth, Fintype.sum_prod_type, Atom.sum_split_eval, realTrace, Complex.ofReal_sum]

/-- No coefficient variation is lost in splitting the real atoms into four signs. -/
theorem variation_extension [Fintype ι] (N K : ℕ) (t : ι → Atom) :
    variation (extension N K t) = (∑ k, ‖maskCoeff N K k‖) * ∑ j, |(t j).weight| := by
  rw [extension, variation_windowed]
  simp only [variation, Fintype.sum_prod_type, Atom.norm_split_coeff, sum_const, card_univ,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  congr 1; apply sum_congr rfl; intros; ring

theorem variation_extension_le [Fintype ι] {N K : ℕ} (hn : N ≤ K) (t : ι → Atom) :
    variation (extension N K t) ≤ (10 * Real.log ((period K : ℝ)+1)) * ∑ j, |(t j).weight| := by
  rw [variation_extension]
  exact mul_le_mul_of_nonneg_right (sum_norm_maskCoeff_le hn) (sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- On the entire requested box this *same global sum* is the compact zero extension,
including zero at the origin. This statement does not impose a condition on `x` outside the box. -/
theorem extension_on_box [Fintype ι] {N K : ℕ} (t : ι → Atom) {x : ℤ} (hx : x ∈ Bias.box K) :
    synth (extension N K t) x = (Bias.evenExt (profile N t) x : ℂ) := by
  rw [synth_extension, mask_on_box hx, Bias.evenExt]
  by_cases h : 0 < x.natAbs ∧ x.natAbs ≤ N
  · rw [if_pos h, dif_pos h, one_mul]
    congr 1
    let i : Fin N := ⟨x.natAbs-1, by omega⟩
    change realTrace t x = profile N t i
    rw [← realTrace_rootInt]
    have hi : Bias.rootInt i = (x.natAbs:ℤ) := by dsimp [Bias.rootInt, i]; omega
    rcases Int.natAbs_eq x with h'|h'
    · rw [show x = Bias.rootInt i by omega]
    · rw [show x = -Bias.rootInt i by omega, realTrace_neg]
  · rw [if_neg h, dif_neg h, zero_mul, Complex.ofReal_zero]

/-- The result is real and even globally, not merely on the box of agreement. -/
theorem extension_real_even [Fintype ι] (N K : ℕ) (t : ι → Atom) (x : ℤ) :
    (synth (extension N K t) x).im = 0 ∧ synth (extension N K t) (-x) = synth (extension N K t) x := by
  constructor
  · rw [synth_extension, mask]; split <;> simp
  · simp [synth_extension]

/-- Convert an ordinary radian chirp to the positive-turn convention, with no
change in its complex coefficient. -/
theorem Chirp.eval_turns (g : Chirp) (x : ℤ) :
    g.eval x = g.coeff * (Real.fourierChar
      ((g.A / (2*Real.pi)) * (x:ℝ)^2 + (g.B / (2*Real.pi)) * x) : ℂ) := by
  have h : 2*Real.pi*((g.A/(2*Real.pi))*(x:ℝ)^2 + (g.B/(2*Real.pi))*x) =
      g.A*x^2 + g.B*x := by field_simp
  rw [Chirp.eval, Real.fourierChar_apply, h, Bias.phase]

/-- Literal finite-family interface. The same data are valid simultaneously at
all integers, including the box endpoints, and repeated coefficients count in TV. -/
theorem exists_extension [Fintype ι] {N K : ℕ} (hn : N ≤ K) (t : ι → Atom)
    (f : Fin N → ℝ) (hf : ∀ i, f i = profile N t i) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (A B : Fin m → ℝ),
      m = 4 * period K * Fintype.card ι ∧
      (∑ j, ‖w j‖) ≤ (10 * Real.log ((period K : ℝ)+1)) * ∑ j, |(t j).weight| ∧
      (∀ x : ℤ, ∑ j, w j * Bias.phase (A j * (x:ℝ)^2 + B j*x) =
        mask N K x * (realTrace t x : ℂ)) ∧
      ∀ x : ℤ, |x| ≤ (K:ℤ) → ∑ j, w j * Bias.phase (A j * (x:ℝ)^2 + B j*x) =
        (Bias.evenExt f x : ℂ) := by
  classical
  let g := extension N K t
  let e := (Fintype.equivFin (Mode ι K)).symm
  refine ⟨Fintype.card (Mode ι K), fun j ↦ (g (e j)).coeff, fun j ↦ (g (e j)).A,
    fun j ↦ (g (e j)).B, ?_, ?_, ?_, ?_⟩
  · simp [Mode, ZMod.card]; ring
  · exact (e.sum_comp (fun j ↦ ‖(g j).coeff‖)).le.trans (variation_extension_le hn t)
  · intro x; exact (e.sum_comp (fun j ↦ (g j).eval x)).trans (synth_extension N K t x)
  · intro x hx
    rw [funext hf]
    exact (e.sum_comp (fun j ↦ (g j).eval x)).trans (extension_on_box t (Bias.mem_box.mpr (abs_le.mp hx)))

private theorem sum_get {α M : Type*} [AddCommMonoid M] (L : List α) (v : α → M) :
    ∑ j, v (L.get j) = (L.map v).sum := by
  conv_rhs => rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Direct interface for a clipped-greedy list `L : List (ℝ × D)`. Its list sum
and list mass here are definitionally `Clip.synthesis` and `Clip.coeffMass`; no
import of the algorithm is needed. An atom in `D` need not come with chosen parameters. -/
theorem exists_list_extension {N K : ℕ} (hn : N ≤ K) {D : Set (Fin N → ℝ)}
    (hD : ∀ φ ∈ D, ∃ a b c : ℝ, φ = Bias.atom a b c) (L : List (ℝ × D)) :
    ∃ g : Mode (Fin L.length) K → Chirp,
      variation g ≤ (10 * Real.log ((period K : ℝ)+1)) * (L.map fun p ↦ |p.1|).sum ∧
      (∀ x ∈ Bias.box K, synth g x =
        (Bias.evenExt (fun i ↦ (L.map fun p ↦ p.1 * p.2.val i).sum) x : ℂ)) ∧
      ∀ x, (synth g x).im = 0 ∧ synth g (-x) = synth g x := by
  classical
  choose a b c habc using fun j : Fin L.length ↦ hD (L.get j).2.val (L.get j).2.property
  let t (j : Fin L.length) : Atom := ⟨(L.get j).1, a j, b j, c j⟩
  have ht : profile N t = fun i ↦ (L.map fun p ↦ p.1 * p.2.val i).sum := by
    funext i
    simpa only [profile, t, ← habc] using sum_get L (fun p ↦ p.1 * p.2.val i)
  refine ⟨extension N K t, ?_, ?_, extension_real_even N K t⟩
  · exact (variation_extension_le hn t).trans_eq
      (congrArg ((10*Real.log ((period K : ℝ)+1)) * ·) (sum_get L fun p ↦ |p.1|))
  · intro x hx; rw [← ht]; exact extension_on_box t hx

end
end Erdos773.ChirpWindow
