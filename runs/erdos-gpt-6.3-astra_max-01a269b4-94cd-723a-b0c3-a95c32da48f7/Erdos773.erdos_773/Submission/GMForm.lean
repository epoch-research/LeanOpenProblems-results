import Submission.GMSpatialData
import Submission.GMMod

/-! # Form on a pair of plane functions -/
noncomputable section
namespace E773.GM
open Filter Finset

def left (p a : ZZ) : ZZ := (P1 p a,P4 p a)
def right (p a : ZZ) : ZZ := (P2 p a,P3 p a)

def bil (r n : ℕ) (W : ZZ → ℝ) (u v : Field2) : ℂ :=
  ∑ p ∈ shell r, (W p:ℂ) * lattice n fun a => u (left p a) * star (v (right p a))

def inn (n : ℕ) (u v : Field2) : ℂ := lattice n fun x => u x * star (v x)

def evalGrid (n : ℕ) {m : ℕ} (A : Leaf m) : Field2 := fun x => A (plane n x) (GU.ofInt m x)

def radial (α : ℝ) (u : Field2) : Field2 := fun x => e (α * (pyU x:ℝ)) * u x

def tensor (f g : Fn) : Field2 := fun x => f x.1 * g x.2

@[simp] theorem emb_re (a : ZZ) : (emb a).re = a.1 := by simp [emb]
@[simp] theorem emb_im (a : ZZ) : (emb a).im = a.2 := by simp [emb]

theorem norm_emb_sq (a : ZZ) : ‖emb a‖ ^ 2 = (pyU a:ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, emb_re, emb_im, pyU]
  push_cast; ring

theorem plane_re (n : ℕ) (a : ZZ) : (plane n a).re = (a.1:ℝ)/n := by
  simp [plane]

theorem plane_im (n : ℕ) (a : ZZ) : (plane n a).im = (a.2:ℝ)/n := by
  simp [plane]

theorem norm_plane (n : ℕ) (a : ZZ) : ‖plane n a‖ = ‖emb a‖ / n := by
  rw [plane, norm_div, Complex.norm_natCast]

theorem norm_plane_sq (n : ℕ) (a : ZZ) : ‖plane n a‖ ^ 2 = (pyU a:ℝ)/(n:ℝ)^2 := by
  rw [norm_plane, div_pow, norm_emb_sq]

theorem norm_emb_bounds (a : ZZ) :
    ((max a.1.natAbs a.2.natAbs:ℕ):ℝ) ≤ ‖emb a‖ ∧ ‖emb a‖ ≤ (a.1.natAbs:ℝ) + a.2.natAbs := by
  have hx := Complex.abs_re_le_norm (emb a)
  have hy := Complex.abs_im_le_norm (emb a)
  simp only [emb_re, emb_im] at hx hy
  rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  refine ⟨max_le hx hy, ?_⟩
  unfold emb
  simpa using norm_add_le ((a.1:ℂ)) ((a.2:ℂ) * Complex.I)

theorem norm_shell {r : ℕ} {p : ZZ} (hp : p ∈ shell r) :
    (r:ℝ) ≤ ‖emb p‖ ∧ ‖emb p‖ ≤ 4*r := by
  obtain ⟨hl,hu⟩ := mem_shell.mp hp
  obtain ⟨h₁,h₂⟩ := norm_emb_bounds p
  refine ⟨(Nat.cast_le.mpr hl).trans h₁,h₂.trans ?_⟩
  have : p.1.natAbs + p.2.natAbs ≤ 4*r := by omega
  exact_mod_cast this

theorem plane_left (n : ℕ) (p a : ZZ) :
    plane n (left p a) = star (emb p) * plane n a := by
  unfold plane
  rw [← mul_div_assoc]
  congr 1
  simp only [left, emb, P1, P4, Int.cast_add, Int.cast_sub, Int.cast_mul, star_add,
    star_mul, star_intCast, Complex.star_def, Complex.conj_I]
  ring_nf; simp [Complex.I_sq]

theorem plane_right (n : ℕ) (p a : ZZ) :
    plane n (right p a) = emb p * plane n a := by
  unfold plane
  rw [← mul_div_assoc]
  congr 1
  simp only [right, emb, P2, P3, Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring_nf; simp [Complex.I_sq]; ring

theorem pyU_left_right (p a : ZZ) : pyU (left p a) = pyU (right p a) := Pyth p a

theorem bil_radial (r n : ℕ) (W : ZZ → ℝ) (u v : Field2) (α : ℝ) :
    bil r n W (radial α u) (radial α v) = bil r n W u v := by
  unfold bil lattice radial
  refine sum_congr rfl fun p _ => congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun a _ => ?_))
  dsimp only
  rw [pyU_left_right, star_mul, mul_comm (star (v _)), mul_mul_mul_comm, e_mul_star, one_mul]

theorem inn_radial (n : ℕ) (u v : Field2) (α : ℝ) :
    inn n (radial α u) (radial α v) = inn n u v := by
  unfold inn lattice radial
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  dsimp only
  rw [star_mul, mul_comm (star (v _)), mul_mul_mul_comm, e_mul_star, one_mul]

theorem Band.mono {r C C' m : ℕ} {K : ℝ} {A : Leaf m} (h : Band r C K A)
    (hr : 0 < r) (hc : C ≤ C') : Band r C' K A := by
  refine ⟨h.1, fun s => ⟨(h.2 s).1,fun x y => ((h.2 s).2.1 x y).trans ?_, (h.2 s).2.2⟩⟩
  have hk : 0 ≤ K := zero_le_one.trans h.1
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  gcongr

theorem Band.mono_K {r C m : ℕ} {K K' : ℝ} {A : Leaf m} (h : Band r C K A)
    (hk : K ≤ K') : Band r C K' A := by
  refine ⟨h.1.trans hk, fun s => ⟨fun x => ((h.2 s).1 x).trans hk,
    fun x y => ((h.2 s).2.1 x y).trans ?_, (h.2 s).2.2⟩⟩
  gcongr

variable [Scale]

section
variable {m : ℕ → ℕ} {A B : ∀ i, Leaf (m i)} {C C' : ℕ}

theorem Nice.mono (h : Nice C A) (hc : C ≤ C') : Nice C' A := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,(h.and R_pos).mono fun i hi => hi.1.mono hi.2 hc⟩

theorem Nice.prod (h : Nice C A) (g : Nice C B) : Nice C (fun i => prodLeaf (A i) (B i)) := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,g⟩ := g
  exact ⟨fun i => 2*k i*l i,((mild_num 2).mul hk).mul hl,
    (h.and g).mono fun _ hi => hi.1.prod hi.2⟩

theorem Nice.proj [∀ i, NeZero (m i)] (h : Nice C A) :
    Nice C (fun i => proj ((R i)^40000) (A i)) := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,(h.and R_pos).mono fun _ hi => hi.1.proj _ (pow_pos hi.2 _)⟩

end

def SpatialMean : Prop := ∀ (m : ℕ → ℕ) [∀ i, NeZero (m i)] (A : ∀ i, Leaf (m i)),
  Mild (vn m) → Nice 13000 A →
  Close (fun i => lattice (N i) (evalGrid (N i) (A i)))
    (fun i => lattice (N i) (evalGrid (N i) (proj ((R i)^40000) (A i))))

def SpatialGram (W : Weights) : Prop := ∀ (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (A B : ∀ i, Leaf (m i)), Mild (vn m) → Nice 13000 A → Nice 13000 B →
  Close (fun i => bil (R i) (N i) (W i) (evalGrid (N i) (A i)) (evalGrid (N i) (B i)))
    (fun i => inn (N i) (evalGrid (N i) (proj ((R i)^40000) (A i)))
      (evalGrid (N i) (proj ((R i)^40000) (B i))))

end E773.GM
