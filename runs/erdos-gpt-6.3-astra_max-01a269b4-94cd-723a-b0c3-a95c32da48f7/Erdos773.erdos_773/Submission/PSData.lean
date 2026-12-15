import Submission.RSMajor

/-! # Projected representatives for packet pairs -/
noncomputable section
namespace E773.GM
open Filter Finset

section
variable {r C m l : ℕ} {K L : ℝ}

/-- View a profile on a refined residue lattice. -/
def pull (h : m ∣ l) (A : Leaf m) : Leaf l := fun x s => A x (GU.red h s)

theorem Band.pull {A : Leaf m} (ha : Band r C K A) (h : m ∣ l) :
    Band r C K (pull h A) := ⟨ha.1, fun _ => ha.2 _⟩

theorem eval_pull (n : ℕ) (h : m ∣ l) (A : Leaf m) :
    evalGrid n (pull h A) = evalGrid n A := by
  funext x; simp only [evalGrid,pull,GU.red_ofInt]

theorem proj_pull [NeZero m] [NeZero l] (J : ℕ) (h : m ∣ l) (A : Leaf m) :
    proj J (pull h A) = pull h (proj J A) := by
  funext x s
  exact GU.avgUnits_red_mul_ratio h s (realProj J A x)

/-- Periodicity of rational phases. -/
theorem e_rat_eq {m : ℕ} [NeZero m] {x y : ℤ} (z : ℤ) (h : (x:ZMod m) = (y:ZMod m)) :
    e ((z:ℝ) / m * x) = e ((z:ℝ) / m * y) := by
  obtain ⟨d,hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp h
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hh : (y:ℝ) - x = m * (d:ℝ) := by exact_mod_cast hd
  rw [show (z:ℝ) / m * y = z / (m:ℝ) * x + ((z*d:ℤ):ℝ) by
    push_cast; field_simp; linear_combination z * hh, e_add_intCast]

/-- Multiply by a phase Lipschitz on the disk. No control of its
Lipschitz constant outside the disk is needed. -/
theorem Band.twist {A : Leaf m} (ha : Band r C K A) (F : Leaf m) (hl : 0 ≤ L)
    (hu : ∀ x s, ‖F x s‖ = 1)
    (hf : ∀ x y s, ‖x‖ ≤ 3 → ‖y‖ ≤ 3 →
        ‖F x s - F y s‖ ≤ L * (r:ℝ)^C * ‖x-y‖) :
    Band r C (K+L*K) (fun x s => F x s * A x s) := by
  have hk : 0 ≤ K := zero_le_one.trans ha.1
  have hle : K ≤ K+L*K := le_add_of_nonneg_right (by positivity)
  refine ⟨ha.1.trans hle,fun s => ⟨?_,?_,?_⟩⟩
  · intro x; rw [norm_mul,hu,one_mul]; exact ((ha.2 s).1 x).trans hle
  · intro x y
    have h : ‖A x s - A y s‖ ≤ (K+L*K) * (r:ℝ)^C * ‖x-y‖ := by
      apply ((ha.2 s).2.1 x y).trans; gcongr
    by_cases hx : ‖x‖ ≤ 3
    · by_cases hy : ‖y‖ ≤ 3
      · apply (norm_sub_le_norm_sub_add_norm_sub _ (F x s * A y s) _).trans
        rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, hu, one_mul]
        calc
          _ ≤ K*(r:ℝ)^C*‖x-y‖ + L*(r:ℝ)^C*‖x-y‖*K :=
            add_le_add ((ha.2 s).2.1 x y) (mul_le_mul (hf x y s hx hy) ((ha.2 s).1 _)
              (norm_nonneg _) (by positivity))
          _ = _ := by ring
      · simpa only [(ha.2 s).2.2 y (not_le.mp hy), mul_zero, sub_zero, norm_mul, hu, one_mul] using h
    · simpa only [(ha.2 s).2.2 x (not_le.mp hx), mul_zero, zero_sub, norm_neg, norm_mul, hu, one_mul] using h
  · intro x hx; simp only [(ha.2 s).2.2 x hx,mul_zero]

end

/-- The second plane function is the rotation projection of the first,
with a common radial modulation factored out. -/
def Model (r n : ℕ) (K : ℝ) (X : Duo) (V : Field2) : Prop :=
  ∃ m : ℕ+, ((m:ℕ):ℝ) ≤ K ∧ ∃ A : Leaf m, Band r 4000 K A ∧
    duo n X = radial X.1.a (evalGrid n A) ∧
    V = radial X.1.a (evalGrid n (proj (r^40000) A))

theorem Model.mono {r n : ℕ} {K L : ℝ} {X : Duo} {V : Field2} (h : Model r n K X V)
    (hle : K ≤ L) : Model r n L X V := by
  obtain ⟨m,hm,A,hA,hh⟩ := h
  exact ⟨m,hm.trans hle,A,hA.mono_K hle,hh⟩

variable [Scale]

def Modeled (X : ℕ → Duo) (V : ℕ → Field2) : Prop :=
  ∃ K : ℕ → ℝ, Mild (val K) ∧ ∀ᶠ i in U, Model (R i) (N i) (K i) (X i) (V i)

theorem Modeled.unpack {X : ℕ → Duo} {V : ℕ → Field2} (h : Modeled X V) :
    ∃ (m : ℕ → ℕ+) (A : ∀ i, Leaf (m i)), Mild (vn fun i => (m i:ℕ)) ∧ Nice 4000 A ∧
      ∀ᶠ i in U, duo (N i) (X i) = radial (X i).1.a (evalGrid (N i) (A i)) ∧
        V i = radial (X i).1.a (evalGrid (N i) (proj ((R i)^40000) (A i))) := by
  obtain ⟨K,hK,h⟩ := h
  unfold Model at h
  obtain ⟨m,hm⟩ := ev_ex.mp h
  obtain ⟨A,hA⟩ := ev_choice (hm.mono fun _ h' => h'.2)
  exact ⟨m,A,hK.mono (vn_nonneg _) (vle.mpr (hm.mono fun _ h' => h'.1)),
    ⟨K,hK,hA.mono fun _ h' => h'.1⟩,hA.mono fun _ h' => h'.2⟩

def CanModel : Prop := ∀ X : ℕ → Duo, GoodDuo X → Active X → ∃ V : ℕ → Field2, Modeled X V

def RadialLift : Prop := ∀ (m : ℕ → ℕ) [∀ i, NeZero (m i)] (A : ∀ i, Leaf (m i))
    (α : ℕ → ℝ), Mild (vn m) → Nice 4000 A → Major 10000 2 (val α) →
  ∃ (l : ℕ → ℕ+) (B : ∀ i, Leaf (l i)), Mild (vn fun i => (l i:ℕ)) ∧ Nice 13000 B ∧
    ∀ᶠ i in U, radial (α i) (evalGrid (N i) (A i)) = evalGrid (N i) (B i) ∧
      radial (α i) (evalGrid (N i) (proj ((R i)^40000) (A i))) =
        evalGrid (N i) (proj ((R i)^40000) (B i))

def ModelMean : Prop := ∀ (X : ℕ → Duo) (V : ℕ → Field2), GoodDuo X → Modeled X V →
  Close (fun i => lattice (N i) (duo (N i) (X i))) (fun i => lattice (N i) (V i))

def ModelGram (W : Weights) : Prop := ∀ (X Y : ℕ → Duo) (V Z : ℕ → Field2),
  GoodDuo X → GoodDuo Y → Modeled X V → Modeled Y Z →
  Close (fun i => bil (R i) (N i) (W i) (duo (N i) (X i)) (duo (N i) (Y i)))
    (fun i => inn (N i) (V i) (Z i))

abbrev Index := ℕ × ℕ

def GoodFamily (S : ℕ → Finset Index) (X : ℕ → Index → Duo) : Prop :=
  ∀ j : ℕ → Index, (∀ᶠ i in U, j i ∈ S i) → GoodDuo (fun i => X i (j i))

def GramFamily (W : Weights) : Prop := ∀ (S : ℕ → Finset Index) (X : ℕ → Index → Duo),
  GoodFamily S X → ∃ V : ℕ → Index → Field2,
  (∀ j : ℕ → Index, (∀ᶠ i in U, j i ∈ S i) →
    Close (fun i => lattice (N i) (duo (N i) (X i (j i))))
      (fun i => lattice (N i) (V i (j i)))) ∧
  (∀ j k : ℕ → Index, (∀ᶠ i in U, j i ∈ S i) → (∀ᶠ i in U, k i ∈ S i) →
    Close (fun i => bil (R i) (N i) (W i) (duo (N i) (X i (j i))) (duo (N i) (X i (k i))))
      (fun i => inn (N i) (V i (j i)) (V i (k i))))

def Expansion (P : ℕ → Field2) : Prop := ∃ (S : ℕ → Finset Index)
    (X : ℕ → Index → Duo) (b : ℕ → Index → ℂ), GoodFamily S X ∧
    Mild (val fun i => ∑ j ∈ S i, ‖b i j‖) ∧
    ∀ᶠ i in U, P i = ∑ j ∈ S i, b i j • duo (N i) (X i j)

def SmoothExpansion (W : Weights) : Prop := ∀ g f : Fam, Structured 500 g → Structured 500 f →
  ∃ P : ℕ → Field2, Expansion P ∧
    Close (fun i => mean g i * mean f i) (fun i => lattice (N i) (P i)) ∧
    Close (L W g g f f) (fun i => bil (R i) (N i) (W i) (P i) (P i))

def GramApprox (W : Weights) : Prop := ∀ P : ℕ → Field2, Expansion P →
  ∃ V : ℕ → Field2, Close (fun i => lattice (N i) (P i)) (fun i => lattice (N i) (V i)) ∧
    Close (fun i => bil (R i) (N i) (W i) (P i) (P i)) (fun i => inn (N i) (V i) (V i))

end E773.GM
