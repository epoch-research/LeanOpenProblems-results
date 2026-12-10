import Submission.Sample

/-! # Normalizing a rank-one constraint on differences of floor vectors

A collision pair of gap `h` fixes a rational line with integer numerator vector `c`.
When equal labels are characterized by membership of their carry differences in
this line, every label fiber is a contiguous interval in one residue modulo `q`:
the least common denominator `q` is the additive order of `c : (ZMod h)^D`.
-/

namespace Erdos138.CollisionRows

/-- Simultaneous denominator of an integer vector divided by a positive integer. -/
theorem normalize {ι : Type*} [Finite ι] {h : ℕ} (hh : 0 < h) (c : ι → ℤ) :
    ∃ q : ℕ, ∃ u : ι → ℤ, 0 < q ∧ q ≤ h ∧ (∀ i, (h:ℤ) * u i = (q:ℤ) * c i) ∧
      (∀ n : ℤ, (q:ℤ) ∣ n ↔ ∀ i, (h:ℤ) ∣ n*c i) := by
  classical
  have : NeZero h := ⟨Nat.ne_of_gt hh⟩
  let v : ι → ZMod h := fun i => c i
  let q := addOrderOf v
  have hnorm (n : ℤ) : (q:ℤ) ∣ n ↔ ∀ i, (h:ℤ) ∣ n*c i := by
    change (addOrderOf v:ℤ) ∣ n ↔ _
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, funext_iff]
    exact forall_congr' fun i => by simp [v, zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hqh : q ∣ h := by
    rw [← Int.natCast_dvd_natCast, hnorm]
    intro i
    exact dvd_mul_right _ _
  have hq := (hnorm q).1 (dvd_refl _)
  choose u hu using hq
  exact ⟨q, u, addOrderOf_pos _, Nat.le_of_dvd hh hqh, fun i => (hu i).symm, hnorm⟩

/-- A linear function stays inside a half-open convex strip between two points. -/
private theorem line_between {a t b m y l r : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : l ≤ y+m*a ∧ y+m*a < r) (hb : l ≤ y+m*b ∧ y+m*b < r) :
    l ≤ y+m*t ∧ y+m*t < r := by
  rcases le_or_gt 0 m with hm|hm
  · exact ⟨ha.1.trans (by gcongr), (show y+m*t ≤ y+m*b by gcongr).trans_lt hb.2⟩
  · exact ⟨hb.1.trans (add_le_add_right (mul_le_mul_of_nonpos_left htb hm.le) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left hat hm.le) _).trans_lt ha.2⟩

/-- One floor coordinate interpolates if the line through the endpoint floor values
has an integer value at the intermediate abscissa. -/
theorem floor_interp {a t b : ℕ} {α β : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    {h : ℕ} (hh : 0<h) {c : ℤ}
    (hends : (h:ℤ)*(⌊α+(b:ℝ)*β⌋ - ⌊α+(a:ℝ)*β⌋) = ((b:ℤ)-(a:ℤ))*c)
    (hint : (h:ℤ) ∣ ((t:ℤ)-(a:ℤ))*c) :
    (h:ℤ)*(⌊α+(t:ℝ)*β⌋ - ⌊α+(a:ℝ)*β⌋) = ((t:ℤ)-(a:ℤ))*c := by
  obtain ⟨m,hm⟩ := hint
  let s := (c:ℝ)/(h:ℝ)
  have hn : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hh)
  have hb : (⌊α+(b:ℝ)*β⌋:ℝ) = (⌊α+(a:ℝ)*β⌋:ℝ) + ((b:ℝ)-(a:ℝ))*s := by
    dsimp only [s]
    field_simp
    have hr : (h:ℝ) * ((⌊α+(b:ℝ)*β⌋:ℝ) - (⌊α+(a:ℝ)*β⌋:ℝ)) = ((b:ℝ)-(a:ℝ))*(c:ℝ) := by exact_mod_cast hends
    rw [mul_comm β (a:ℝ)]
    linarith
  have ht : ((t:ℝ)-(a:ℝ))*s = (m:ℝ) := by
    dsimp only [s]
    field_simp
    have hr : ((t:ℝ)-(a:ℝ))*(c:ℝ)=(h:ℝ)*(m:ℝ) := by exact_mod_cast hm
    linarith
  let y := α - (⌊α+(a:ℝ)*β⌋:ℝ) + (a:ℝ)*s
  let g := fun x : ℝ => y + (β-s)*x
  have ha' : 0 ≤ g a ∧ g a < 1 := by
    have ha := Int.floor_eq_iff.mp (rfl : ⌊α+(a:ℝ)*β⌋=⌊α+(a:ℝ)*β⌋)
    dsimp [g,y]; constructor <;> linarith
  have hb' : 0 ≤ g b ∧ g b < 1 := by
    have hf := Int.floor_eq_iff.mp (rfl : ⌊α+(b:ℝ)*β⌋=⌊α+(b:ℝ)*β⌋)
    dsimp [g,y]; constructor <;> linarith
  have hm' : 0 ≤ g t ∧ g t < 1 := line_between (by exact_mod_cast hat) (by exact_mod_cast htb) ha' hb'
  have he : ⌊α+(t:ℝ)*β⌋ = ⌊α+(a:ℝ)*β⌋+m := by
    apply Int.floor_eq_iff.mpr
    push_cast
    dsimp [g,y] at hm'
    constructor <;> linarith
  rw [he,hm]
  ring

/-- Every label has consecutive sites within a single residue modulo the normalized
common denominator, and all equal-label floor differences obey the normalized equation. -/
theorem rows_of_line {k h : ℕ} {α ι : Type*} [Finite ι]
    (hh : 0 < h) (f : Fin k → α) (ρ : ι → Fin k → ℤ) (x y : ι → ℝ)
    (hρ : ∀ i t, ρ i t = ⌊x i + (t.val:ℝ)*y i⌋)
    (c : ι → ℤ) (hcol : ∀ s t : Fin k, f s = f t ↔
      ∀ i, (h:ℤ)*(ρ i t - ρ i s) = ((t.val:ℤ)-(s.val:ℤ))*c i) :
    ∃ q : ℕ, ∃ u : ι → ℤ, 0 < q ∧ q ≤ h ∧ (∀ i, (h:ℤ)*u i = (q:ℤ)*c i) ∧
      Sample.Intervals f q ∧ (∀ s t : Fin k, f s = f t ↔
        ∀ i, (q:ℤ)*(ρ i t-ρ i s) = ((t.val:ℤ)-(s.val:ℤ))*u i) := by
  classical
  obtain ⟨q,u,hq,hqh,hu,hden⟩ := normalize hh c
  refine ⟨q,u,hq,hqh,hu,Sample.intervals_of_convex ⟨?_,?_⟩,?_⟩
  · intro s t hs
    apply Nat.modEq_iff_dvd.mpr
    apply (hden _).2
    exact fun i => ⟨_, ((hcol s t).1 hs i).symm⟩
  · intro a b t hab hat htb hmod
    apply Eq.symm
    apply (hcol _ _).2
    intro i
    rw [hρ i t,hρ i a]
    have he := (hcol _ _).1 hab i
    rw [hρ i a,hρ i b] at he
    exact floor_interp hat htb hh he ((hden _).1 (Nat.modEq_iff_dvd.mp hmod.symm) i)
  · intro s t
    rw [hcol]
    have hn : (h:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hh
    have hqn : (q:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
    apply forall_congr'
    intro i
    constructor
    · intro he
      apply mul_left_cancel₀ hn
      calc (h:ℤ)*((q:ℤ)*(ρ i t-ρ i s)) = (q:ℤ)*((h:ℤ)*(ρ i t-ρ i s)) := by ring
        _ = ((t.val:ℤ)-(s.val:ℤ))*((q:ℤ)*c i) := by rw [he]; ring
        _ = _ := by rw [← hu]; ring
    · intro he
      apply mul_left_cancel₀ hqn
      calc (q:ℤ)*((h:ℤ)*(ρ i t-ρ i s)) = (h:ℤ)*((q:ℤ)*(ρ i t-ρ i s)) := by ring
        _ = ((t.val:ℤ)-(s.val:ℤ))*((h:ℤ)*u i) := by rw [he]; ring
        _ = _ := by rw [hu]; ring

/-- Exact ordered-collision API: the floor is written `α+β*t`. The common
integer step is coordinatewise between zero and its denominator. -/
theorem rows_of_collision {k : ℕ} {α ι : Type*} [Finite ι]
    (f : Fin k → α) (ρ : ι → Fin k → ℤ) (x y : ι → ℝ)
    (hρ : ∀ i t, ρ i t = ⌊x i + y i*(t.val:ℝ)⌋)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (s₀ t₀ : Fin k) (hst : s₀.val < t₀.val)
    (hcol : ∀ s t : Fin k, f t = f s ↔ ∀ i,
      ((t₀.val - s₀.val : ℕ):ℤ) * (ρ i t - ρ i s) =
        ((t.val:ℤ)-(s.val:ℤ)) * (ρ i t₀ - ρ i s₀)) :
    ∃ q : ℕ, ∃ u : ι → ℤ, 0 < q ∧ q ≤ t₀.val-s₀.val ∧
      (∀ i, ((t₀.val-s₀.val:ℕ):ℤ)*u i = (q:ℤ)*(ρ i t₀-ρ i s₀)) ∧
      (∀ i, 0 ≤ u i ∧ u i ≤ (q:ℤ)) ∧ Sample.Intervals f q ∧
      (∀ s t : Fin k, f t = f s ↔
        ∀ i, (q:ℤ)*(ρ i t-ρ i s) = ((t.val:ℤ)-(s.val:ℤ))*u i) := by
  let h := t₀.val - s₀.val
  have hh : 0 < h := Nat.sub_pos_of_lt hst
  obtain ⟨q,u,hq,hqh,hu,hrows,hsl⟩ := rows_of_line hh f ρ x y
    (fun i t => (hρ i t).trans (by rw [mul_comm])) (fun i => ρ i t₀ - ρ i s₀)
    (fun s t => eq_comm.trans (hcol s t))
  refine ⟨q,u,hq,hqh,hu,?_,hrows,fun s t => eq_comm.trans (hsl s t)⟩
  intro i
  have hf : x i + y i*(s₀.val:ℝ) ≤ x i + y i*(t₀.val:ℝ) := by
    have := (hy i).1; gcongr
  have hf₀ : 0 ≤ ρ i t₀ - ρ i s₀ := by rw [hρ,hρ]; exact sub_nonneg.mpr (Int.floor_mono hf)
  have hf₁ : ρ i t₀ - ρ i s₀ ≤ (h:ℤ) := by
    rw [hρ,hρ,sub_le_iff_le_add', ← Int.floor_add_natCast]
    apply Int.floor_mono
    rw [Nat.cast_sub hst.le]
    have hs' : (s₀.val:ℝ) ≤ t₀.val := by exact_mod_cast hst.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr (hy i).2)]
  have hhz : (0:ℤ) < h := by exact_mod_cast hh
  have hqz : (0:ℤ) ≤ q := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_right _ hhz
    rw [hu]; exact mul_nonneg hqz hf₀
  · apply le_of_mul_le_mul_left (a := (h:ℤ)) _ hhz
    rw [hu, mul_comm (h:ℤ) (q:ℤ)]
    exact mul_le_mul_of_nonneg_left hf₁ hqz

end Erdos138.CollisionRows
