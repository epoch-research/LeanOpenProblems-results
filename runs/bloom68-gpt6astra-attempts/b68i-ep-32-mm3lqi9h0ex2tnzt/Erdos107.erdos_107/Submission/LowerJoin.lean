import Submission.Coordinates
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Choose.Sum

/-!
# Realizable separated joins

Finite indexed point families are joined by translating the right family.
`exists_high` proves geometric realizability using explicit finite bounds.
`High.bounds` proves the cup, cap, and four-point-obstruction recurrences.
No assumptions about abstract order-type realizability are used.
-/
open EuclideanGeometry
namespace Erdos107.Lower

variable {α β : Type*}

def Cup (p : α → ℝ²) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, p a 0 < p b 0 → p b 0 < p c 0 →
    0 < orient (p a) (p b) (p c)

def Cap (p : α → ℝ²) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, p a 0 < p b 0 → p b 0 < p c 0 →
    orient (p a) (p b) (p c) < 0

/-- Two forbidden four-point orientation patterns. All convex sets avoid them. -/
def Good (p : α → ℝ²) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s,
    p a 0 < p b 0 → p b 0 < p c 0 → p c 0 < p d 0 →
    (orient (p a) (p b) (p c) < 0 →
      0 < orient (p a) (p b) (p d) →
      0 < orient (p a) (p c) (p d) →
      0 < orient (p b) (p c) (p d) → False) ∧
    (orient (p a) (p b) (p c) < 0 →
      orient (p a) (p b) (p d) < 0 →
      orient (p a) (p c) (p d) < 0 →
      0 < orient (p b) (p c) (p d) → False)

structure Regular (p : α → ℝ²) : Prop where
  inj : Function.Injective (fun a ↦ p a 0)
  gp : ∀ a b c, p a 0 < p b 0 → p b 0 < p c 0 → orient (p a) (p b) (p c) ≠ 0

structure Bounds (p : α → ℝ²) (u c h : ℕ) : Prop where
  cup : ∀ s, Cup p s → s.card ≤ u
  cap : ∀ s, Cap p s → s.card ≤ c
  good : ∀ s, Good p s → s.card ≤ h

structure Same (p q : α → ℝ²) : Prop where
  lt : ∀ a b, q a 0 < q b 0 ↔ p a 0 < p b 0
  det : ∀ a b c, orient (q a) (q b) (q c) = orient (p a) (p b) (p c)

lemma Same.cup {p q : α → ℝ²} (h : Same p q) {s : Finset α} (hs : Cup q s) : Cup p s := by
  intro a ha b hb c hc hab hbc
  rw [← h.det]
  exact hs a ha b hb c hc ((h.lt _ _).mpr hab) ((h.lt _ _).mpr hbc)

lemma Same.cap {p q : α → ℝ²} (h : Same p q) {s : Finset α} (hs : Cap q s) : Cap p s := by
  intro a ha b hb c hc hab hbc
  rw [← h.det]
  exact hs a ha b hb c hc ((h.lt _ _).mpr hab) ((h.lt _ _).mpr hbc)

lemma Same.good {p q : α → ℝ²} (h : Same p q) {s : Finset α} (hs : Good q s) : Good p s := by
  intro a ha b hb c hc d hd hab hbc hcd
  simpa only [h.det] using hs a ha b hb c hc d hd
    ((h.lt _ _).mpr hab) ((h.lt _ _).mpr hbc) ((h.lt _ _).mpr hcd)

lemma Same.regular {p q : α → ℝ²} (h : Same p q) (hp : Regular p) : Regular q := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply hp.inj
    rcases lt_trichotomy (p a 0) (p b 0) with hh | hh | hh
    · exact False.elim (((h.lt a b).mpr hh).ne hab)
    · exact hh
    · exact False.elim (((h.lt b a).mpr hh).ne hab.symm)
  · intro a b c hab hbc
    rw [h.det]
    exact hp.gp _ _ _ ((h.lt _ _).mp hab) ((h.lt _ _).mp hbc)

lemma Same.bounds {p q : α → ℝ²} {u c k : ℕ} (h : Same p q) (hp : Bounds p u c k) :
    Bounds q u c k :=
  ⟨fun s hs ↦ hp.cup s (h.cup hs), fun s hs ↦ hp.cap s (h.cap hs),
    fun s hs ↦ hp.good s (h.good hs)⟩

lemma orient_shift (a b c v : ℝ²) :
    orient (a + v) (b + v) (c + v) = orient a b c := by
  simp only [orient, PiLp.add_apply]
  ring

lemma finite_upper [Fintype α] (f : α → ℝ) : ∃ M : ℝ, ∀ a, f a < M := by
  classical
  refine ⟨(∑ a, |f a|) + 1, fun a ↦ ?_⟩
  have ha : |f a| ≤ ∑ a, |f a| := Finset.single_le_sum (fun b _ ↦ abs_nonneg (f b)) (Finset.mem_univ a)
  have := le_abs_self (f a)
  linarith

structure High (p : α → ℝ²) (q : β → ℝ²) : Prop where
  sep : ∀ a b, p a 0 < q b 0
  left : ∀ a b c, p a 0 < p b 0 → 0 < orient (p a) (p b) (q c)
  right : ∀ a b c, q b 0 < q c 0 → orient (p a) (q b) (q c) < 0

/-- The join is realized by a horizontal and vertical translation, not by an
abstract assumption about order types. -/
theorem exists_high [Fintype α] [Fintype β] (p : α → ℝ²) (q : β → ℝ²) :
    ∃ q' : β → ℝ², Same q q' ∧ High p q' := by
  obtain ⟨X, hX⟩ := finite_upper (fun ab : α × β ↦ p ab.1 0 - q ab.2 0)
  let r : β → ℝ² := fun b ↦ q b + point X 0
  obtain ⟨Y₁, hY₁⟩ := finite_upper
    (fun abc : α × α × β ↦ -orient (p abc.1) (p abc.2.1) (r abc.2.2) /
      (p abc.2.1 0 - p abc.1 0))
  obtain ⟨Y₂, hY₂⟩ := finite_upper
    (fun abc : α × β × β ↦ orient (p abc.1) (r abc.2.1) (r abc.2.2) /
      (r abc.2.2 0 - r abc.2.1 0))
  let Y := max Y₁ Y₂
  let q' : β → ℝ² := fun b ↦ r b + point 0 Y
  have hx (b : β) : q' b 0 = q b 0 + X := by simp [q', r, point]
  have hrx (b : β) : q' b 0 = r b 0 := by simp [q', point]
  refine ⟨q', ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro a b
    simp only [hx, add_lt_add_iff_right]
  · intro a b c
    dsimp [q', r]
    rw [orient_shift, orient_shift]
  · intro a b
    rw [hx]
    have := hX (a, b)
    dsimp at this
    linarith
  · intro a b c hab
    have hh : -orient (p a) (p b) (r c) / (p b 0 - p a 0) < Y :=
      (hY₁ (a, b, c)).trans_le (le_max_left _ _)
    have hh' := (div_lt_iff₀ (sub_pos.mpr hab)).mp hh
    have he : orient (p a) (p b) (q' c) =
        orient (p a) (p b) (r c) + (p b 0 - p a 0) * Y := by
      simp only [q', orient, PiLp.add_apply]
      change (p b 0 - p a 0) * (r c 1 + Y - p a 1) -
        (r c 0 + 0 - p a 0) * (p b 1 - p a 1) = _
      ring
    rw [he]
    nlinarith
  · intro a b c hbc
    have hbc' : r b 0 < r c 0 := by simpa only [hrx] using hbc
    have hh : orient (p a) (r b) (r c) / (r c 0 - r b 0) < Y :=
      (hY₂ (a, b, c)).trans_le (le_max_right _ _)
    have hh' := (div_lt_iff₀ (sub_pos.mpr hbc')).mp hh
    have he : orient (p a) (q' b) (q' c) =
        orient (p a) (r b) (r c) - (r c 0 - r b 0) * Y := by
      simp only [q', orient, PiLp.add_apply]
      change (r b 0 + 0 - p a 0) * (r c 1 + Y - p a 1) -
        (r c 0 + 0 - p a 0) * (r b 1 + Y - p a 1) = _
      ring
    rw [he]
    nlinarith


lemma High.regular {p : α → ℝ²} {q : β → ℝ²}
    (H : High p q) (hp : Regular p) (hq : Regular q) : Regular (Sum.elim p q) := by
  constructor
  · intro a b he
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (hp.inj he)
    · exact False.elim ((H.sep a b).ne he)
    · exact False.elim ((H.sep b a).ne he.symm)
    · exact congrArg Sum.inr (hq.inj he)
  · intro a b c hab hbc
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
    · exact hp.gp a b c hab hbc
    · exact (H.left a b c hab).ne'
    · exact False.elim (lt_asymm hbc (H.sep c b))
    · exact (H.right a b c hbc).ne
    · exact False.elim (lt_asymm hab (H.sep b a))
    · exact False.elim (lt_asymm hab (H.sep b a))
    · exact False.elim (lt_asymm hbc (H.sep c b))
    · exact hq.gp a b c hab hbc

lemma Cup.toLeft {p : α → ℝ²} {q : β → ℝ²} {s : Finset (α ⊕ β)}
    (hs : Cup (Sum.elim p q) s) : Cup p s.toLeft := by
  intro a ha b hb c hc hab hbc
  exact hs (.inl a) (Finset.mem_toLeft.mp ha) (.inl b) (Finset.mem_toLeft.mp hb)
    (.inl c) (Finset.mem_toLeft.mp hc) hab hbc

lemma Cup.toRight {p : α → ℝ²} {q : β → ℝ²} {s : Finset (α ⊕ β)}
    (hs : Cup (Sum.elim p q) s) : Cup q s.toRight := by
  intro a ha b hb c hc hab hbc
  exact hs (.inr a) (Finset.mem_toRight.mp ha) (.inr b) (Finset.mem_toRight.mp hb)
    (.inr c) (Finset.mem_toRight.mp hc) hab hbc

lemma Cap.toLeft {p : α → ℝ²} {q : β → ℝ²} {s : Finset (α ⊕ β)}
    (hs : Cap (Sum.elim p q) s) : Cap p s.toLeft := by
  intro a ha b hb c hc hab hbc
  exact hs (.inl a) (Finset.mem_toLeft.mp ha) (.inl b) (Finset.mem_toLeft.mp hb)
    (.inl c) (Finset.mem_toLeft.mp hc) hab hbc

lemma Cap.toRight {p : α → ℝ²} {q : β → ℝ²} {s : Finset (α ⊕ β)}
    (hs : Cap (Sum.elim p q) s) : Cap q s.toRight := by
  intro a ha b hb c hc hab hbc
  exact hs (.inr a) (Finset.mem_toRight.mp ha) (.inr b) (Finset.mem_toRight.mp hb)
    (.inr c) (Finset.mem_toRight.mp hc) hab hbc

lemma Good.toLeft {p : α → ℝ²} {q : β → ℝ²} {s : Finset (α ⊕ β)}
    (hs : Good (Sum.elim p q) s) : Good p s.toLeft := by
  intro a ha b hb c hc d hd hab hbc hcd
  exact hs (.inl a) (Finset.mem_toLeft.mp ha) (.inl b) (Finset.mem_toLeft.mp hb)
    (.inl c) (Finset.mem_toLeft.mp hc) (.inl d) (Finset.mem_toLeft.mp hd) hab hbc hcd

lemma Good.toRight {p : α → ℝ²} {q : β → ℝ²} {s : Finset (α ⊕ β)}
    (hs : Good (Sum.elim p q) s) : Good q s.toRight := by
  intro a ha b hb c hc d hd hab hbc hcd
  exact hs (.inr a) (Finset.mem_toRight.mp ha) (.inr b) (Finset.mem_toRight.mp hb)
    (.inr c) (Finset.mem_toRight.mp hc) (.inr d) (Finset.mem_toRight.mp hd) hab hbc hcd

lemma ordered_pair {p : α → ℝ²} (hp : Regular p) {s : Finset α} (hs : 1 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, p a 0 < p b 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hs
  rcases lt_or_gt_of_ne (hp.inj.ne hab) with h | h
  · exact ⟨a, ha, b, hb, h⟩
  · exact ⟨b, hb, a, ha, h⟩

/-- The three elementary upper recurrences for a realizable high join. -/
theorem High.bounds {p : α → ℝ²} {q : β → ℝ²} (H : High p q)
    (rp : Regular p) (rq : Regular q)
    {u₁ c₁ h₁ u₂ c₂ h₂ u c h : ℕ}
    (bp : Bounds p u₁ c₁ h₁) (bq : Bounds q u₂ c₂ h₂)
    (hu₁ : u₁ + 1 ≤ u) (hu₂ : u₂ ≤ u)
    (hc₁ : c₁ ≤ c) (hc₂ : c₂ + 1 ≤ c)
    (hh₁ : h₁ ≤ h) (hh₂ : h₂ ≤ h) (hh : u₁ + c₂ ≤ h) :
    Bounds (Sum.elim p q) u c h := by
  constructor
  · intro s hs
    have hc := s.card_toLeft_add_card_toRight
    have hl := bp.cup s.toLeft hs.toLeft
    have hr := bq.cup s.toRight hs.toRight
    by_cases he : s.toLeft.card = 0
    · omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
    have hb : s.toRight.card ≤ 1 := by
      by_contra hn
      obtain ⟨b, hb, c, hcs, hbc⟩ := ordered_pair rq (by omega : 1 < s.toRight.card)
      have hn := hs (.inl a) (Finset.mem_toLeft.mp ha)
        (.inr b) (Finset.mem_toRight.mp hb) (.inr c) (Finset.mem_toRight.mp hcs)
        (H.sep a b) hbc
      have hp := H.right a b c hbc
      exact (lt_asymm hn hp)
    omega
  · intro s hs
    have hc := s.card_toLeft_add_card_toRight
    have hl := bp.cap s.toLeft hs.toLeft
    have hr := bq.cap s.toRight hs.toRight
    by_cases he : s.toRight.card = 0
    · omega
    obtain ⟨c, hcs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
    have hb : s.toLeft.card ≤ 1 := by
      by_contra hn
      obtain ⟨a, ha, b, hb, hab⟩ := ordered_pair rp (by omega : 1 < s.toLeft.card)
      have hn := hs (.inl a) (Finset.mem_toLeft.mp ha)
        (.inl b) (Finset.mem_toLeft.mp hb) (.inr c) (Finset.mem_toRight.mp hcs)
        hab (H.sep b c)
      have hp := H.left a b c hab
      exact (lt_asymm hn hp)
    omega
  · intro s hs
    have hc := s.card_toLeft_add_card_toRight
    have hl := bp.good s.toLeft hs.toLeft
    have hr := bq.good s.toRight hs.toRight
    by_cases he : s.toLeft.card = 0
    · omega
    by_cases hf : s.toRight.card = 0
    · omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
    obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hf)
    have hcup : Cup p s.toLeft := by
      intro a ha b hb c hcs hab hbc
      rcases lt_or_gt_of_ne (rp.gp a b c hab hbc) with hn | hn
      · exact False.elim ((hs (.inl a) (Finset.mem_toLeft.mp ha)
          (.inl b) (Finset.mem_toLeft.mp hb) (.inl c) (Finset.mem_toLeft.mp hcs)
          (.inr d₀) (Finset.mem_toRight.mp hd₀) hab hbc (H.sep c d₀)).1
          hn (H.left a b d₀ hab) (H.left a c d₀ (hab.trans hbc)) (H.left b c d₀ hbc))
      · exact hn
    have hcap : Cap q s.toRight := by
      intro b hb c hcs d hd hbc hcd
      rcases lt_or_gt_of_ne (rq.gp b c d hbc hcd) with hn | hn
      · exact hn
      · exact False.elim ((hs (.inl a₀) (Finset.mem_toLeft.mp ha₀)
          (.inr b) (Finset.mem_toRight.mp hb) (.inr c) (Finset.mem_toRight.mp hcs)
          (.inr d) (Finset.mem_toRight.mp hd) (H.sep a₀ b) hbc hcd).2
          (H.right a₀ b c hbc) (H.right a₀ b d (hbc.trans hcd)) (H.right a₀ c d hcd) hn)
    have := bp.cup s.toLeft hcup
    have := bq.cap s.toRight hcap
    omega

end Erdos107.Lower
