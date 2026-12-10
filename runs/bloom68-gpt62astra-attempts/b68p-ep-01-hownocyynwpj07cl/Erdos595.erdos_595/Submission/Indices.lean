import FormalConjecturesUtil
import Submission.Fiber

/-! # Well-ordered indices forcing a monochromatic triangle

For each target vertex, scan its predecessors in order, retaining a vertex if it agrees
with the target as seen from every vertex already retained. In the absence of a
monochromatic triangle the retained vertices have distinct colors to the target. -/

namespace E595

universe u

section Histories

variable {I : Type u} [LinearOrder I] [WellFoundedLT I] (f : I → I → ℕ)

private abbrev Triangle :=
  ∃ i j k : I, i < j ∧ j < k ∧ f i j = f i k ∧ f i j = f j k

/-- `kept f x y` means that `y` is retained while scanning the predecessors of `x`. -/
private def kept (x : I) : I → Prop :=
  WellFoundedLT.fix (motive := fun _ : I => Prop) fun y prev =>
    y < x ∧ ∀ z (hz : z < y), prev z hz → f z y = f z x

private theorem kept_iff {x y : I} :
    kept f x y ↔ y < x ∧ ∀ z, z < y → kept f x z → f z y = f z x := by
  rw [kept, WellFoundedLT.fix_eq]

private theorem color_ne (hn : ¬Triangle f) {x a b : I}
    (ha : kept f x a) (hb : kept f x b) (hab : a < b) : f a x ≠ f b x := by
  intro he
  obtain ⟨hbx, hmatch⟩ := (kept_iff f).1 hb
  have hm := hmatch a hab ha
  exact hn ⟨a, b, x, hab, hbx, hm, hm.trans he⟩

private theorem eq_of_color_eq (hn : ¬Triangle f) {x a b : I}
    (ha : kept f x a) (hb : kept f x b) (h : f a x = f b x) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (color_ne f hn ha hb hab h).elim
  · exact hab
  · exact (color_ne f hn hb ha hba h.symm).elim

/-- The set of colors strictly earlier in the history. -/
private def prefixColors (x y : I) : Set ℕ :=
  {c | ∃ z : I, z < y ∧ kept f x z ∧ f z x = c}

private theorem prefix_ne_of_lt (hn : ¬Triangle f) {x a b : I}
    (ha : kept f x a) (hab : a < b) : prefixColors f x a ≠ prefixColors f x b := by
  intro h
  have hm : f a x ∈ prefixColors f x b := ⟨a, hab, ha, rfl⟩
  rw [← h] at hm
  obtain ⟨z, hza, hz, he⟩ := hm
  exact color_ne f hn hz ha hza he

private theorem eq_of_prefix_eq (hn : ¬Triangle f) {x a b : I}
    (ha : kept f x a) (hb : kept f x b) (h : prefixColors f x a = prefixColors f x b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (prefix_ne_of_lt f hn ha hab h).elim
  · exact hab
  · exact (prefix_ne_of_lt f hn hb hba h.symm).elim

/-- Record each retained color together with the set of all colors preceding it. -/
private noncomputable def historyCode (x : I) (c : ℕ) : Option (Set ℕ) := by
  classical
  exact if h : ∃ y, kept f x y ∧ f y x = c then some (prefixColors f x h.choose) else none

private theorem code_at_color (hn : ¬Triangle f) {x y : I} (hy : kept f x y) :
    historyCode f x (f y x) = some (prefixColors f x y) := by
  classical
  have h : ∃ z, kept f x z ∧ f z x = f y x := ⟨y, hy, rfl⟩
  rw [historyCode, dif_pos h, eq_of_color_eq f hn h.choose_spec.1 hy h.choose_spec.2]

private theorem realize_color {x : I} {c : ℕ} {s : Set ℕ} (hc : historyCode f x c = some s) :
    ∃ y, kept f x y ∧ f y x = c ∧ prefixColors f x y = s := by
  classical
  unfold historyCode at hc
  split at hc
  next h => exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, Option.some.inj hc⟩
  next _ => contradiction

/-- Histories with the same code agree point by point up to the smaller target. -/
private theorem code_ne_of_lt (hn : ¬Triangle f) {a b : I} (hab : a < b) :
    historyCode f a ≠ historyCode f b := by
  intro hc
  have agree (y : I) : y < a → (kept f a y ↔ kept f b y) ∧ (kept f a y → f y a = f y b) := by
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      intro hya
      have prev (z : I) (hzy : z < y) := ih z hzy (hzy.trans hya)
      have hmem : kept f a y ↔ kept f b y := by
        constructor
        · intro h
          refine (kept_iff f).2 ⟨hya.trans hab, ?_⟩
          intro z hzy hz
          have hz' := (prev z hzy).1.mpr hz
          exact (((kept_iff f).1 h).2 z hzy hz').trans ((prev z hzy).2 hz')
        · intro h
          refine (kept_iff f).2 ⟨hya, ?_⟩
          intro z hzy hz
          exact (((kept_iff f).1 h).2 z hzy ((prev z hzy).1.mp hz)).trans ((prev z hzy).2 hz).symm
      refine ⟨hmem, ?_⟩
      intro hy
      have hp : prefixColors f a y = prefixColors f b y := by
        ext n
        constructor
        · rintro ⟨z, hzy, hz, rfl⟩
          exact ⟨z, hzy, (prev z hzy).1.mp hz, ((prev z hzy).2 hz).symm⟩
        · rintro ⟨z, hzy, hz, rfl⟩
          have hz' := (prev z hzy).1.mpr hz
          exact ⟨z, hzy, hz', (prev z hzy).2 hz'⟩
      have hca := code_at_color f hn hy
      rw [hc] at hca
      obtain ⟨w, hw, hwc, hwp⟩ := realize_color f hca
      have hwy := eq_of_prefix_eq f hn hw (hmem.mp hy) (hwp.trans hp)
      exact (hwy ▸ hwc).symm
  -- The smaller target itself is now retained for the larger target.
  have hba : kept f b a := (kept_iff f).2 ⟨hab, fun z hza hz =>
    (agree z hza).2 ((agree z hza).1.mpr hz)⟩
  have hcb := code_at_color f hn hba
  rw [← hc] at hcb
  obtain ⟨w, hw, hwc, _⟩ := realize_color f hcb
  have hwa := ((kept_iff f).1 hw).1
  exact color_ne f hn ((agree w hwa).1.mp hw) hba hwa (((agree w hwa).2 hw).symm.trans hwc)

private theorem historyCode_injective (hn : ¬Triangle f) : Function.Injective (historyCode f) := by
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (code_ne_of_lt f hn hab h).elim
  · exact hab
  · exact (code_ne_of_lt f hn hba h.symm).elim

end Histories

/-- A well-ordered index set on which every countable edge coloring has a monochromatic triangle. -/
theorem exists_index : ∃ (I : Type u) (o : LinearOrder I) (_ : @WellFoundedLT I o.toLT),
    ∀ f : I → I → ℕ, ∃ i j k, i < j ∧ j < k ∧ f i j = f i k ∧ f i j = f j k := by
  classical
  let Code := ULift.{u} (ℕ → Option (Set ℕ))
  let I := Set Code
  obtain ⟨o, wf⟩ := exists_wellFoundedLT I
  refine ⟨I, o, wf, ?_⟩
  intro f
  by_contra hn
  exact Function.cantor_injective (fun x : I => (ULift.up (historyCode f x) : Code))
    (ULift.up_injective.comp (historyCode_injective f hn))

end E595
