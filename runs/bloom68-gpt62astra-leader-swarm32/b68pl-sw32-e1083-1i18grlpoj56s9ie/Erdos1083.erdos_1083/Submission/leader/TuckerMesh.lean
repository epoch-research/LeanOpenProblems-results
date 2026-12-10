import Mathlib

/-!
# An antipodal cubical grid, with its hemisphere chains

`Cell n` represents a cubical cell by twice its integer-grid center. Odd
coordinates correspond to intervals, even coordinates to points. Cubical
chains use coefficients in `ZMod 2`, so there are no orientation signs.
`H M n j` is the positive hemisphere of the `j`-sphere in the boundary
of a coordinate `(j+1)`-cube of radius `2*M`, embedded by padding with zeros.
-/

namespace TuckerMesh

noncomputable section
open Finset
abbrev K := ZMod 2
abbrev Cell (n : ℕ) := Fin n → ℤ
abbrev Chain (n : ℕ) := Cell n →₀ K

def unit {n : ℕ} (c : Cell n) : Chain n := Finsupp.single c 1

private lemma unit_ext {n : ℕ} {V : Type*} [AddCommMonoid V] [Module K V]
    {f g : Chain n →ₗ[K] V} (h : ∀ c, f (unit c) = g (unit c)) : f = g := by
  apply Finsupp.lhom_ext
  intro c r
  have hr : r • unit c = Finsupp.single c r := by simp [unit]
  simpa only [← map_smul, hr] using congrArg (r • ·) (h c)

/-- Put the chain in the coordinate slice (or stack) with given first center. -/
def front {n : ℕ} (z : ℤ) : Chain n →ₗ[K] Chain (n+1) :=
  Finsupp.lmapDomain K K (fun c : Cell n => (Fin.cons z c : Cell (n+1)))

@[simp] lemma front_unit {n} (z : ℤ) (c : Cell n) : front z (unit c) = unit (Fin.cons z c) := by
  simp [front, unit, Finsupp.lmapDomain_apply]

def flip (n : ℕ) : Chain n →ₗ[K] Chain n := Finsupp.lmapDomain K K (- ·)

@[simp] lemma flip_unit {n} (c : Cell n) : flip n (unit c) = unit (-c) := by
  simp [flip, unit, Finsupp.lmapDomain_apply]

private lemma neg_cons {n} (z : ℤ) (c : Cell n) : -(Fin.cons z c : Cell (n+1)) = Fin.cons (-z) (-c) := by
  ext i; cases i using Fin.cases <;> rfl

@[simp] lemma flip_front {n} (z : ℤ) (A : Chain n) :
    flip (n+1) (front z A) = front (-z) (flip n A) := by
  have h : (flip (n+1)).comp (front z) = (front (-z)).comp (flip n) := by
    apply unit_ext; intro c; simp [neg_cons]
  exact LinearMap.congr_fun h A

@[simp] lemma flip_flip {n} (A : Chain n) : flip n (flip n A) = A := by
  have h : (flip n).comp (flip n) = LinearMap.id := by
    apply unit_ext; simp
  exact LinearMap.congr_fun h A

/-- Codimension in the grid is the number of point coordinates; dimension
is the number of interval (odd) coordinates. -/
def dim : {n : ℕ} → Cell n → ℕ
  | 0, _ => 0
  | _+1, c => (if c 0 % 2 = 1 then 1 else 0) + dim (Fin.tail c)

@[simp] lemma dim_cons {n} (z : ℤ) (c : Cell n) :
    dim (Fin.cons z c) = (if z % 2 = 1 then 1 else 0) + dim c := by simp [dim]

@[simp] lemma dim_neg {n} (c : Cell n) : dim (-c) = dim c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail c, neg_cons, dim_cons, dim_cons, ih]
    simp

/-- `a` is a (possibly equal) subface of `b`. -/
def Below {n} (a b : Cell n) : Prop :=
  ∀ i, a i = b i ∨ (b i % 2 = 1 ∧ (a i = b i - 1 ∨ a i = b i + 1))

lemma below_refl {n} (a : Cell n) : Below a a := fun _ => Or.inl rfl

lemma below_trans {n} {a b c : Cell n} (h : Below a b) (g : Below b c) : Below a c := by
  intro i; specialize h i; specialize g i; omega

lemma below_neg {n} {a b : Cell n} (h : Below a b) : Below (-a) (-b) := by
  intro i; simp only [Pi.neg_apply]; specialize h i; omega

lemma below_close {n} {a b : Cell n} (h : Below a b) (i : Fin n) : |a i - b i| ≤ 1 := by
  rw [abs_le]; specialize h i; omega

def OnShell (M : ℕ) {n} (c : Cell n) : Prop :=
  (∀ i, |c i| ≤ 2*(M : ℤ)) ∧ ∃ i, |c i| = 2*(M : ℤ)

@[simp] lemma onshell_neg {M n} {c : Cell n} : OnShell M (-c) ↔ OnShell M c := by
  simp [OnShell]

lemma below_onshell {M n} {a b : Cell n} (h : Below a b) (g : OnShell M b) : OnShell M a := by
  obtain ⟨gb, i, hi⟩ := g
  constructor
  · intro j; specialize h j; specialize gb j
    rw [abs_le] at gb ⊢
    omega
  · use i
    specialize h i
    have hh : a i = b i := by rw [abs_eq_max_neg] at hi; omega
    rwa [hh]

/-- Cubical boundary, splitting off the first coordinate recursively. -/
def bd : (n : ℕ) → Chain n →ₗ[K] Chain n
  | 0 => 0
  | n+1 => Finsupp.linearCombination K fun c : Cell (n+1) =>
      front (c 0) (bd n (unit (Fin.tail c))) +
        if c 0 % 2 = 1 then
          (front (c 0-1) (unit (Fin.tail c)) + front (c 0+1) (unit (Fin.tail c))) else 0

lemma bd_front {n} (z : ℤ) (A : Chain n) :
    bd (n+1) (front z A) = front z (bd n A) +
      if z % 2 = 1 then front (z-1) A + front (z+1) A else 0 := by
  have h : (bd (n+1)).comp (front z) =
      (front z).comp (bd n) + if z % 2 = 1 then front (z-1) + front (z+1) else 0 := by
    apply unit_ext
    intro c
    rw [LinearMap.comp_apply, front_unit, bd]
    simp only [unit, Finsupp.linearCombination_single, one_smul, Fin.cons_zero, Fin.tail_cons,
      LinearMap.add_apply, LinearMap.comp_apply]
    split <;> rfl
  have hh := LinearMap.congr_fun h A
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at hh
  by_cases hz : z % 2 = 1 <;> simpa [hz] using hh

lemma bd_bd {n} (A : Chain n) : bd n (bd n A) = 0 := by
  induction n with
  | zero => simp [bd]
  | succ n ih =>
    have h : (bd (n+1)).comp (bd (n+1)) = 0 := by
      apply unit_ext
      intro c
      rw [← Fin.cons_self_tail c]
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← front_unit]
      rw [bd_front]
      by_cases hz : c 0 % 2 = 1
      · have hm : (c 0 - 1) % 2 ≠ 1 := by omega
        have hp : (c 0 + 1) % 2 ≠ 1 := by omega
        simp only [hz, if_true, map_add, bd_front, hm, hp, if_false, add_zero, ih, map_zero, zero_add,
          ZModModule.add_self]
      · simp [hz, bd_front, ih]
    exact LinearMap.congr_fun h A

lemma bd_flip {n} (A : Chain n) : bd n (flip n A) = flip n (bd n A) := by
  induction n with
  | zero => simp [bd]
  | succ n ih =>
    have h : (bd (n+1)).comp (flip (n+1)) = (flip (n+1)).comp (bd (n+1)) := by
      apply unit_ext
      intro c; rw [← Fin.cons_self_tail c]
      simp only [LinearMap.comp_apply, ← front_unit, flip_front, bd_front, map_add, ih]
      by_cases hz : c 0 % 2 = 1
      · have hneg : (-c 0) % 2 = 1 := by omega
        simp only [hz, hneg, if_true, map_add, flip_front]
        rw [show -(c 0 - 1) = -c 0 + 1 by omega, show -(c 0 + 1) = -c 0 - 1 by omega,
          add_comm (front (-c 0 - 1) _)]
      · simp [hz]
    exact LinearMap.congr_fun h A


/-- Positive ribbon along the first coordinate, made of `M` adjacent intervals. -/
def ribbon {n : ℕ} (M : ℕ) : Chain n →ₗ[K] Chain (n+1) :=
  ∑ i ∈ Finset.range M, front (2*(i : ℤ)+1)

lemma ribbon_zero {n} (A : Chain n) : ribbon 0 A = 0 := by simp [ribbon]

lemma ribbon_succ {n} (M : ℕ) (A : Chain n) : ribbon (M+1) A =
    ribbon M A + front (2*(M : ℤ)+1) A := by simp [ribbon, sum_range_succ]

lemma bd_ribbon {n} (M : ℕ) (A : Chain n) :
    bd (n+1) (ribbon M A) = ribbon M (bd n A) + (front 0 A + front (2*(M:ℤ)) A) := by
  induction M with
  | zero => simp [ribbon_zero, ZModModule.add_self]
  | succ M ih =>
    simp only [ribbon_succ, map_add, ih, bd_front, Nat.cast_succ]
    have h₁ : (2*(M:ℤ)+1) % 2 = 1 := by omega
    have h₂ : 2*(M:ℤ)+1+1 = 2*((M:ℤ)+1) := by omega
    simp only [h₁, if_true, add_sub_cancel_right, h₂]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]

/-- Full cube in the given dimension (a sum of top-dimensional cells). -/
def box (M : ℕ) : (n : ℕ) → Chain n
  | 0 => unit 0
  | n+1 => ribbon M (box M n) + flip (n+1) (ribbon M (box M n))

@[simp] lemma flip_box (M n : ℕ) : flip n (box M n) = box M n := by
  cases n <;> simp [box, add_comm]

/-- Upper hemisphere in the ambient cube of dimension `n+1`. -/
def hemi (M n : ℕ) : Chain (n+1) :=
  front (2*(M : ℤ)) (box M n) + ribbon M (bd n (box M n))

lemma bd_hemi (M n : ℕ) : bd (n+1) (hemi M n) = front 0 (bd n (box M n)) := by
  simp [hemi, bd_ribbon, bd_front, bd_bd, add_left_comm, ZModModule.add_self]

lemma hemi_total (M n : ℕ) : hemi M n + flip (n+1) (hemi M n) = bd (n+1) (box M (n+1)) := by
  simp only [box, map_add, bd_flip, bd_ribbon, hemi, flip_front, flip_box, neg_zero]
  abel_nf
  simp [two_zsmul, ZModModule.add_self]

/-- The positive `j`-hemisphere supported in the last `j+1` coordinates
of the `n`-dimensional cube. The definition for `n ≤ j` is immaterial. -/
def H (M : ℕ) : (n j : ℕ) → Chain n
  | 0, _ => 0
  | n+1, j => if j = n then hemi M n else front 0 (H M n j)

@[simp] lemma H_top (M n : ℕ) : H M (n+1) n = hemi M n := by simp [H]

lemma H_embed {M n j : ℕ} (h : j ≠ n) : H M (n+1) j = front 0 (H M n j) := by simp [H, h]

lemma bd_H_succ {M n j : ℕ} (h : j+1 < n) :
    bd n (H M n (j+1)) = H M n j + flip n (H M n j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j+1 = n
    · subst n
      rw [H_top, bd_hemi, H_embed (by omega), H_top, flip_front, neg_zero, ← map_add, hemi_total]
    · rw [H_embed he, bd_front, H_embed (by omega : j ≠ n), ih (by omega), flip_front]
      simp

lemma H_zero_point {M n : ℕ} (hn : 0 < n) : ∃ c, H M n 0 = unit c := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨Fin.cons (2*(M:ℤ)) (0 : Cell 0), by simp [hemi, box, bd]⟩
    | succ n =>
      obtain ⟨c, hc⟩ := ih (by omega)
      exact ⟨Fin.cons 0 c, by rw [H_embed (by omega), hc, front_unit]⟩


/-! ## Support of the boundary and the hemispheres -/

private lemma mem_add {n} {A B : Chain n} {a} (h : a ∈ (A+B).support) :
    a ∈ A.support ∨ a ∈ B.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_add h)

private lemma mem_front {n} {A : Chain n} {a z} (h : a ∈ (front z A).support) :
    ∃ b ∈ A.support, a = Fin.cons z b := by
  classical
  obtain ⟨b, hb, hh⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨b, hb, hh.symm⟩

private lemma mem_flip {n} {A : Chain n} {a} (h : a ∈ (flip n A).support) :
    ∃ b ∈ A.support, a = -b := by
  classical
  obtain ⟨b, hb, hh⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨b, hb, hh.symm⟩

@[simp] lemma mem_unit {n} {a b : Cell n} : a ∈ (unit b).support ↔ a = b := by simp [unit]

private lemma mem_ribbon {n M} {A : Chain n} {a} (h : a ∈ (ribbon M A).support) :
    ∃ (i : ℕ), i < M ∧ ∃ b ∈ A.support, a = Fin.cons (2*(i:ℤ)+1) b := by
  rw [ribbon, LinearMap.sum_apply] at h
  obtain ⟨i, hi, hai⟩ := Finsupp.mem_support_finsetSum a h
  exact ⟨i, Finset.mem_range.mp hi, mem_front hai⟩

private lemma below_cons {n} {z w : ℤ} {a b : Cell n}
    (hw : z = w ∨ w % 2 = 1 ∧ (z = w-1 ∨ z = w+1)) (h : Below a b) :
    Below (Fin.cons z a) (Fin.cons w b) := by
  intro i; cases i using Fin.cases with
  | zero => exact hw
  | succ i => exact h i

lemma bd_unit_support {n} {a b : Cell n} (ha : a ∈ (bd n (unit b)).support) :
    Below a b ∧ dim a + 1 = dim b := by
  induction n with
  | zero => simp [bd] at ha
  | succ n ih =>
    let z := b 0; let c := Fin.tail b
    have he : b = Fin.cons z c := (Fin.cons_self_tail b).symm
    rw [he, ← front_unit, bd_front] at ha
    rw [he]
    rcases mem_add ha with ha | ha
    · obtain ⟨p, hp, rfl⟩ := mem_front ha
      obtain ⟨hpc, hpd⟩ := ih hp
      exact ⟨below_cons (Or.inl rfl) hpc, by simp only [dim_cons]; omega⟩
    · split at ha
      next hz =>
        rcases mem_add ha with ha | ha
        · obtain ⟨p, hp, rfl⟩ := mem_front ha
          obtain rfl := mem_unit.mp hp
          exact ⟨below_cons (Or.inr ⟨hz, Or.inl rfl⟩) (below_refl _), by
            simp only [dim_cons, hz, if_true]; split <;> omega⟩
        · obtain ⟨p, hp, rfl⟩ := mem_front ha
          obtain rfl := mem_unit.mp hp
          exact ⟨below_cons (Or.inr ⟨hz, Or.inr rfl⟩) (below_refl _), by
            simp only [dim_cons, hz, if_true]; split <;> omega⟩
      next => simp at ha

lemma bd_unit_dim0 {n} {c : Cell n} (h : dim c = 0) : bd n (unit c) = 0 := by
  ext a
  by_contra hne
  have hh := (bd_unit_support (a:=a) (b:=c) (Finsupp.mem_support_iff.mpr hne)).2
  omega

private lemma bound_cons {n M : ℕ} {c : Cell n} {z : ℤ}
    (hz : |z| ≤ 2*(M:ℤ)) (hc : ∀ i, |c i| ≤ 2*(M:ℤ)) :
    ∀ i, |(Fin.cons z c : Cell (n+1)) i| ≤ 2*(M:ℤ) := by
  intro i; cases i using Fin.cases with
  | zero => exact hz
  | succ i => exact hc i

private lemma shell_cons {n M : ℕ} {c : Cell n} {z : ℤ}
    (hz : |z| ≤ 2*(M:ℤ)) (hc : OnShell M c) : OnShell M (Fin.cons z c) := by
  obtain ⟨_, ⟨i, hi⟩⟩ := hc
  exact ⟨bound_cons hz ‹_›, i.succ, hi⟩

private lemma dim_ribbon_cell {n} (i : ℕ) (c : Cell n) :
    dim (Fin.cons (2*(i:ℤ)+1) c) = dim c + 1 := by
  have h : (2*(i:ℤ)+1) % 2 = 1 := by omega
  simp [h, Nat.add_comm]

private lemma bound_ribbon_coord {i M : ℕ} (hi : i < M) : |2*(i:ℤ)+1| ≤ 2*(M:ℤ) := by
  rw [abs_le]; omega

lemma box_support {M n} {c : Cell n} (h : c ∈ (box M n).support) :
    (∀ i, |c i| ≤ 2*(M:ℤ)) ∧ dim c = n := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, rfl⟩
  | succ n ih =>
    have step (a) (ha : a ∈ (ribbon M (box M n)).support) :
        (∀ i, |a i| ≤ 2*(M:ℤ)) ∧ dim a = n+1 := by
      obtain ⟨i, hi, b, hb, rfl⟩ := mem_ribbon ha
      obtain ⟨h₁, h₂⟩ := ih hb
      exact ⟨bound_cons (bound_ribbon_coord hi) h₁, by rw [dim_ribbon_cell, h₂]⟩
    rw [box] at h
    rcases mem_add h with hc | hc
    · exact step c hc
    · obtain ⟨a, ha, rfl⟩ := mem_flip hc
      simpa using step a ha

lemma hemi_support {M n} {c : Cell (n+1)} (h : c ∈ (hemi M n).support) :
    OnShell M c ∧ dim c = n := by
  induction n with
  | zero =>
    rw [hemi] at h
    rcases mem_add h with h | h
    · obtain ⟨a, _, rfl⟩ := mem_front h
      have hz : |2*(M:ℤ)| = 2*(M:ℤ) := abs_of_nonneg (by positivity)
      exact ⟨⟨bound_cons hz.le (fun i => i.elim0), 0, hz⟩, by simp [dim]⟩
    · simp [bd] at h
  | succ n ih =>
    rw [hemi] at h
    rcases mem_add h with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_front h
      obtain ⟨h₁, h₂⟩ := box_support ha
      have hz : |2*(M:ℤ)| = 2*(M:ℤ) := abs_of_nonneg (by positivity)
      exact ⟨⟨bound_cons hz.le h₁, 0, hz⟩, by simp [h₂]⟩
    · obtain ⟨i, hi, b, hb, rfl⟩ := mem_ribbon h
      rw [← hemi_total] at hb
      have hb' : OnShell M b ∧ dim b = n := by
        rcases mem_add hb with h₁ | h₂
        · exact ih h₁
        · obtain ⟨a, ha, rfl⟩ := mem_flip h₂
          simpa using ih ha
      exact ⟨shell_cons (bound_ribbon_coord hi) hb'.1, by rw [dim_ribbon_cell, hb'.2]⟩

lemma H_support {M n j} (hj : j < n) {c : Cell n} (hc : c ∈ (H M n j).support) :
    OnShell M c ∧ dim c = j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j; rw [H_top] at hc; exact hemi_support hc
    · rw [H_embed h] at hc
      obtain ⟨a, ha, rfl⟩ := mem_front hc
      obtain ⟨h₁, h₂⟩ := ih (by omega) ha
      exact ⟨shell_cons (by simp) h₁, by simp [h₂]⟩

/-- The (ungraded) sum of the coefficients. -/
def augment (n : ℕ) : Chain n →ₗ[K] K := Finsupp.linearCombination K (fun _ => 1)

@[simp] lemma augment_unit {n} (c : Cell n) : augment n (unit c) = 1 := by simp [augment, unit]

@[simp] lemma augment_front {n} (z : ℤ) (A : Chain n) :
    augment (n+1) (front z A) = augment n A := by
  have h : (augment (n+1)).comp (front z) = augment n := by
    apply unit_ext; simp
  exact LinearMap.congr_fun h A

@[simp] lemma augment_bd {n} (A : Chain n) : augment n (bd n A) = 0 := by
  induction n with
  | zero => simp [bd]
  | succ n ih =>
    have h : (augment (n+1)).comp (bd (n+1)) = 0 := by
      apply unit_ext
      intro c; rw [← Fin.cons_self_tail c]
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← front_unit, bd_front, map_add,
        augment_front, ih, zero_add]
      split <;> simp [ZModModule.add_self]
    exact LinearMap.congr_fun h A

end
end TuckerMesh
