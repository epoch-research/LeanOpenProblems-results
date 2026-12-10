import Submission.WalkData

/-!
# The base episode and the binary episode step

In `step E` the plus output of the root succeeds immediately. Its minus output must
succeed in two successive copies of `E`. The witnesses for subgroup membership are
integer flows (also for signed inputs); it is only in the soundness proof that we
assume a nonnegative input and ternary differences.
-/

namespace E1Walk

/-- No split and no successes: all the input fails. -/
def base : Episode Empty where
  flow := {
    carrier := {t | t.2.2 = t.1}
    zero_mem' := rfl
    add_mem' := fun hf hg => congrArg₂ (· + ·) hf hg
    neg_mem' := fun hf => congrArg Neg.neg hf }
  H := 1
  u := 1
  posH := by decide
  posu := by decide
  axis := rfl
  axis_eq := by
    intro h f hf
    change f = h at hf
    simp [hf]
  cover := fun h _ => ⟨Empty.elim, h, rfl⟩
  sound := by
    intro h d f hf _ hh
    change f = h at hf
    subst f
    exact ⟨hh, le_rfl, fun _ => Subsingleton.elim _ _, fun hz => by simp [hz]⟩

variable {ι : Type} [Fintype ι]

/-- The fraction of failures on the axis is at most one, by soundness at `d = 0`. -/
theorem Episode.u_le_H (E : Episode ι) : E.u ≤ E.H := by
  have ht := E.sound E.H 0 E.u E.axis (by simp) (by positivity)
  exact_mod_cast ht.2.1

/-- Every integral multiple of the distinguished axis flow is available. -/
theorem Episode.axis_mul (E : Episode ι) (k : ℤ) :
    (k * E.H, (0, k * E.u)) ∈ E.flow := by
  simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul, Int.cast_id] using
    E.flow.zsmul_mem E.axis k

private abbrev Nodes (ι : Type) := Option (Sum ι ι)

private abbrev left (d : Nodes ι → ℤ) : ι → ℤ := fun i => d (some (.inl i))
private abbrev right (d : Nodes ι → ℤ) : ι → ℤ := fun i => d (some (.inr i))

/-- `x,y` are the signed plus/minus flows, and `l,r` the two failure flows. -/
private def Joined (E : Episode ι) (h : ℤ) (d : Nodes ι → ℤ) (f : ℤ) : Prop :=
  ∃ x y l r : ℤ, x + y = h ∧ x - y = d none ∧
    (y, (left d, l)) ∈ E.flow ∧ (y - l, (right d, r)) ∈ E.flow ∧ l + r = f

private def joinedFlow (E : Episode ι) : AddSubgroup (Triple (Nodes ι)) where
  carrier := {t | Joined E t.1 t.2.1 t.2.2}
  zero_mem' := ⟨0, 0, 0, 0, rfl, rfl, E.flow.zero_mem, E.flow.zero_mem, rfl⟩
  add_mem' := by
    rintro ⟨h, d, f⟩ ⟨h', d', f'⟩ ⟨x, y, l, r, hs, hd, hl, hr, hf⟩
      ⟨x', y', l', r', hs', hd', hl', hr', hf'⟩
    dsimp only at hs hd hf hs' hd' hf'
    refine ⟨x + x', y + y', l + l', r + r', ?_, ?_, E.flow.add_mem hl hl', ?_, ?_⟩
    · change x + x' + (y + y') = h + h'
      omega
    · change x + x' - (y + y') = d none + d' none
      omega
    · rw [show y + y' - (l + l') = (y - l) + (y' - l') by abel]
      exact E.flow.add_mem hr hr'
    · change l + l' + (r + r') = f + f'
      omega
  neg_mem' := by
    rintro ⟨h, d, f⟩ ⟨x, y, l, r, hs, hd, hl, hr, hf⟩
    dsimp only at hs hd hf
    refine ⟨-x, -y, -l, -r, ?_, ?_, E.flow.neg_mem hl, ?_, ?_⟩
    · change -x + -y = -h
      omega
    · change -x - -y = -(d none)
      omega
    · rw [show -y - -l = -(y - l) by abel]
      exact E.flow.neg_mem hr
    · change -l + -r = -f
      omega

/-- Rounding one bit makes the two half-flows integral, even for negative inputs. -/
private theorem root_cover (h a : ℤ) :
    ∃ (b : Bool) (x y : ℤ), x + y = h ∧ x - y = a - (b.toNat : ℤ) := by
  by_cases he : (h + a) % 2 = 0
  · refine ⟨false, (h + a) / 2, h - (h + a) / 2, by omega, ?_⟩
    change (h + a) / 2 - (h - (h + a) / 2) = a - 0
    omega
  · refine ⟨true, (h + a) / 2, h - (h + a) / 2, by omega, ?_⟩
    change (h + a) / 2 - (h - (h + a) / 2) = a - 1
    omega

private theorem joined_cover (E : Episode ι) (h : ℤ) (d : Nodes ι → ℤ) :
    ∃ (b : Nodes ι → Bool) (f : ℤ), Joined E h (d - bits b) f := by
  obtain ⟨b₀, x, y, hs, hd⟩ := root_cover h (d none)
  obtain ⟨bl, l, hl⟩ := E.cover y (left d)
  obtain ⟨br, r, hr⟩ := E.cover (y - l) (right d)
  let b : Nodes ι → Bool
    | none => b₀
    | some (.inl i) => bl i
    | some (.inr i) => br i
  exact ⟨b, l + r, x, y, l, r, hs, hd, hl, hr, rfl⟩

private theorem joined_sound (E : Episode ι) (h : ℤ) (d : Nodes ι → ℤ) (f : ℤ)
    (ht : Joined E h d f) (hd : ∀ i, |d i| ≤ 1) (hh : 0 ≤ h) :
    0 ≤ f ∧ f ≤ h ∧ (h = 0 → d = 0) ∧ (f = 0 → ∑ i, d i = h) := by
  obtain ⟨x, y, l, r, hs, ha, hl, hr, hf⟩ := ht
  obtain ⟨ham, hap⟩ := abs_le.mp (hd none)
  -- Since the split is integral, |x - y| ≤ 1 and 0 ≤ x + y already force both nonnegative.
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  obtain ⟨hl₀, hly, hlz, hls⟩ := E.sound y _ l hl (fun i => hd (some (.inl i))) hy
  obtain ⟨hr₀, hry, hrz, hrs⟩ :=
    E.sound (y - l) _ r hr (fun i => hd (some (.inr i))) (by omega)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hz
    have hdl := hlz (by omega)
    have hdr := hrz (by omega)
    funext i
    cases i with
    | none => change d none = 0; omega
    | some j =>
      cases j with
      | inl i => exact congrFun hdl i
      | inr i => exact congrFun hdr i
  · intro hz
    -- Both failures vanish; the child grades are then y and y - l = y.
    have sl := hls (by omega)
    have sr := hrs (by omega)
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    change d none + ((∑ i, left d i) + ∑ i, right d i) = h
    omega

private theorem joined_axis (E : Episode ι) :
    Joined E (2 * (E.H : ℤ) ^ 2) 0 (2 * (E.H : ℤ) * E.u - (E.u : ℤ) ^ 2) := by
  let H : ℤ := E.H
  let u : ℤ := E.u
  change Joined E (2 * H ^ 2) 0 (2 * H * u - u ^ 2)
  refine ⟨H * H, H * H, H * u, (H - u) * u, by ring, sub_self _, E.axis_mul H, ?_, by ring⟩
  rw [show H * H - H * u = (H - u) * H by ring]
  exact E.axis_mul (H - u)

private theorem joined_axis_eq (E : Episode ι) (h f : ℤ) (ht : Joined E h 0 f) :
    2 * (E.H : ℤ) ^ 2 * f = (2 * (E.H : ℤ) * E.u - (E.u : ℤ) ^ 2) * h := by
  obtain ⟨x, y, l, r, hs, ha, hl, hr, hf⟩ := ht
  change x - y = 0 at ha
  have hxy : x = y := by omega
  subst x
  have al := E.axis_eq y l hl
  have ar := E.axis_eq (y - l) r hr
  rw [← hs, ← hf]
  linear_combination 2 * ((E.H : ℤ) - E.u) * al + 2 * (E.H : ℤ) * ar

private theorem u_sq_lt (E : Episode ι) : E.u ^ 2 < 2 * E.H * E.u := by
  rw [pow_two]
  apply Nat.mul_lt_mul_of_pos_right _ E.posu
  have := E.u_le_H
  have := E.posH
  omega

/-- Adjoin a root split: plus succeeds, minus goes through two copies of `E` in series. -/
def step (E : Episode ι) : Episode (Option (Sum ι ι)) where
  flow := joinedFlow E
  H := 2 * E.H ^ 2
  u := 2 * E.H * E.u - E.u ^ 2
  posH := by have := E.posH; positivity
  posu := Nat.sub_pos_of_lt (u_sq_lt E)
  axis := by
    change Joined E (↑(2 * E.H ^ 2 : ℕ)) 0 (↑(2 * E.H * E.u - E.u ^ 2 : ℕ))
    simpa only [Nat.cast_sub (u_sq_lt E).le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      joined_axis E
  axis_eq := by
    intro h f ht
    simpa only [Nat.cast_sub (u_sq_lt E).le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      joined_axis_eq E h f ht
  cover := joined_cover E
  sound := joined_sound E

/-- Membership at the base says exactly that the failure is the entire input. -/
@[simp] theorem mem_base_flow {h f : ℤ} {d : Empty → ℤ} :
    (h, (d, f)) ∈ base.flow ↔ f = h := Iff.rfl

/-- Membership in the recursive subgroup, with no sign restrictions on the witnesses. -/
theorem mem_step_flow (E : Episode ι) {h f : ℤ} {d : Option (Sum ι ι) → ℤ} :
    (h, (d, f)) ∈ (step E).flow ↔
      ∃ x y l r : ℤ, x + y = h ∧ x - y = d none ∧
        (y, (fun i => d (some (.inl i)), l)) ∈ E.flow ∧
        (y - l, (fun i => d (some (.inr i)), r)) ∈ E.flow ∧ l + r = f := Iff.rfl

@[simp] theorem base_H : base.H = 1 := rfl
@[simp] theorem base_u : base.u = 1 := rfl
@[simp] theorem step_H (E : Episode ι) : (step E).H = 2 * E.H ^ 2 := rfl
@[simp] theorem step_u (E : Episode ι) : (step E).u = 2 * E.H * E.u - E.u ^ 2 := rfl

/-- The base failure ratio is one. -/
theorem base_ratio : (base.u : ℝ) / base.H = 1 := by simp

/-- Exact failure-ratio recurrence; `Episode.u_le_H` ensures the natural subtraction
in `step_u` is not truncated. -/
theorem step_ratio (E : Episode ι) :
    ((step E).u : ℝ) / (step E).H =
      (E.u : ℝ) / E.H - ((E.u : ℝ) / E.H) ^ 2 / 2 := by
  simp only [step_u, step_H, Nat.cast_sub (u_sq_lt E).le, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hH : (E.H : ℝ) ≠ 0 := by exact_mod_cast E.posH.ne'
  field_simp [hH]

end E1Walk

#print axioms E1Walk.base
#print axioms E1Walk.step
#print axioms E1Walk.base_ratio
#print axioms E1Walk.step_ratio
