import Submission.RoundFrame

/-!
# Rounding almost translations

Instead of a set of words, we use the entire set of maps with tracking error at
most 0.002. This contains all products `s b * (s a)⁻¹`. It has a gap in the
Hamming distances, and products of two of its elements can be rounded back to it.
-/

open Finset
open scoped Classical BigOperators
namespace EP713.Round
noncomputable section

variable {X G : Type} [Fintype X]

lemma Close.cancel_right {w u v : Equiv.Perm X} {e : ℝ}
    (h : Close e (u * w) (v * w)) : Close e u v := by
  simpa using h.right w⁻¹

namespace Tracks
variable {P : X → Prop} {s : X → Equiv.Perm X} {e d : ℝ} {u v : Equiv.Perm X}

lemma weaken (h : Tracks P s e u) (he : e ≤ d) : Tracks P s d u := by
  unfold Tracks at *
  exact (h.weaken he).mono fun _ ha => ⟨ha.1, ha.2.1, ha.2.2.weaken he⟩

lemma inv (h : Tracks P s e u) : Tracks P s e u⁻¹ := by
  unfold Tracks at *
  refine (h.comp u⁻¹).mono ?_
  intro a ha
  have hu : u (u⁻¹ a) = a := by simp
  rw [hu] at ha
  exact ⟨ha.2.1, ha.1, by simpa using ha.2.2.symm.left u⁻¹⟩

lemma mul (h : Tracks P s e u) (k : Tracks P s d v) : Tracks P s (e + d) (u * v) := by
  unfold Tracks at *
  refine ((h.comp v).and k).mono ?_
  rintro a ⟨hu, hv⟩
  refine ⟨hv.1, hu.2.1, ?_⟩
  simpa only [add_comm d e, mul_assoc, Equiv.Perm.mul_apply] using
    (hv.2.2.left u).trans hu.2.2

end Tracks

/-- A separated family of representatives of the tracking maps. -/
structure Net (F : Frame X) (G : Type) where
  f : G → Equiv.Perm X
  tracks : ∀ g, Tracks F.P F.s (2/1000) (f g)
  sep : ∀ g h, hd (f g) (f h) < 1/2 → g = h
  cover : ∀ w, Tracks F.P F.s (2/1000) w → ∃ g, Close (1/100) (f g) w

namespace Frame
variable (F : Frame X) [Nonempty X]

/-- Compare the two maps on a common successful input. If they are not
far apart, the two output labels must coincide. -/
lemma gap {u v : Equiv.Perm X} (hu : Tracks F.P F.s (2/1000) u)
    (hv : Tracks F.P F.s (2/1000) v) (h : hd u v < 1/2) : Close (1/100) u v := by
  unfold Tracks at hu hv
  obtain ⟨a, ⟨_, hpa, ha⟩, ⟨_, hpb, hb⟩⟩ := (hu.and hv).witness (by norm_num)
  have he : u a = v a := by
    by_contra hn
    have hc : Close (1/2) u v := h.le
    have ht := ha.symm.trans ((hc.right (F.s a)).trans hb)
    exact (ht.lt (d := 9/10) (by norm_num)).not_ge (F.far _ _ hpa hpb hn)
  rw [he] at ha
  exact (ha.trans hb.symm).cancel_right.weaken (by norm_num)

/-- A tracking map can be rounded to a two-letter word by using any
one successful input. -/
lemma round_word {w : Equiv.Perm X} (hw : Tracks F.P F.s (4/1000) w) :
    ∃ u, Tracks F.P F.s (2/1000) u ∧ Close (4/1000) u w := by
  unfold Tracks at hw
  obtain ⟨a, _, _, ha⟩ := hw.witness (by norm_num)
  refine ⟨F.s (w a) * (F.s a)⁻¹, ((F.step _).mul (F.step a).inv).weaken (by norm_num), ?_⟩
  simpa using ha.symm.right (F.s a)⁻¹

/-- Quotient by the small side of the gap, taking one permutation per class. -/
lemma hasNet : ∃ G : Type, ∃ _ : Fintype G, Nonempty (Net F G) := by
  let D := {w : Equiv.Perm X // Tracks F.P F.s (2/1000) w}
  let R : Setoid D := {
    r := fun u v => hd u.val v.val < 1/2
    iseqv := {
      refl := fun u => (Close.self u.val (le_refl 0)).lt (by norm_num)
      symm := fun {u v} h => (F.gap u.property v.property h).symm.lt (by norm_num)
      trans := fun {u v w} h k => ((F.gap u.property v.property h).trans
        (F.gap v.property w.property k)).lt (by norm_num) } }
  refine ⟨Quotient R, Fintype.ofFinite _, ⟨⟨fun g => g.out.val, fun g => g.out.property, ?_, ?_⟩⟩⟩
  · intro g h hgh
    have eq : Quotient.mk R g.out = Quotient.mk R h.out := Quotient.sound hgh
    exact g.out_eq.symm.trans (eq.trans h.out_eq)
  · intro w hw
    let u : D := ⟨w, hw⟩
    refine ⟨Quotient.mk R u, F.gap (Quotient.mk R u).out.property hw ?_⟩
    exact Quotient.mk_out (s := R) u

end Frame

namespace Likely

/-- Double counting: for some input, most of the maps succeed. -/
lemma flip [Fintype G] [Nonempty G] [Nonempty X] {p : G → X → Prop} {e : ℝ}
    (h : ∀ g, Likely e (p g)) : ∃ a, Likely e (fun g => p g a) := by
  have ht : (𝔼 a, 𝔼 g, err (p g a)) ≤ e := by
    rw [expect_comm]
    exact expect_le univ_nonempty fun g _ => h g
  obtain ⟨a, _, ha⟩ := exists_le_of_expect_le univ_nonempty ht
  exact ⟨a, ha⟩

lemma card_le [Nonempty X] {p : X → Prop} {e : ℝ} (h : Likely e p) (f : X → G)
    (t : Finset G) (hf : ∀ x, p x → f x ∈ t)
    (hinj : ∀ x y, p x → p y → f x = f y → x = y) :
    (1 - e) * (Fintype.card X : ℝ) ≤ (t.card : ℝ) := by
  refine (iff_card.mp h).trans ?_
  norm_cast
  apply card_le_card_of_injOn f
  · exact fun x hx => hf x (mem_filter.mp hx).2
  · exact fun x hx y hy => hinj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2

end Likely

namespace Net
variable {F : Frame X} (N : Net F G)

lemma one_approx : ∃ g, Close (1/50) (N.f g) 1 := by
  have h : Tracks F.P F.s (2/1000) 1 := by
    unfold Tracks
    refine (F.dense.weaken (by norm_num)).mono ?_
    intro a ha
    simpa using And.intro ha (Close.self (F.s a) (by norm_num : (0 : ℝ) ≤ 2/1000))
  obtain ⟨g, hg⟩ := N.cover 1 h
  exact ⟨g, hg.weaken (by norm_num)⟩

lemma inv_approx (g : G) : ∃ h, Close (1/50) (N.f h) (N.f g)⁻¹ := by
  obtain ⟨h, hh⟩ := N.cover _ (N.tracks g).inv
  exact ⟨h, hh.weaken (by norm_num)⟩

lemma rep_approx (a : X) : ∃ g, Close (1/100) (N.f g) (F.s a) :=
  N.cover _ ((F.step a).weaken (by norm_num))

variable [Nonempty X]

lemma mul_approx (g h : G) : ∃ k, Close (1/50) (N.f k) (N.f g * N.f h) := by
  obtain ⟨w, hw, hclose⟩ := F.round_word (((N.tracks g).mul (N.tracks h)).weaken (by norm_num))
  obtain ⟨k, hk⟩ := N.cover w hw
  exact ⟨k, (hk.trans hclose).weaken (by norm_num)⟩

include N in
/-- For a fixed input, distinct successful representatives yield distinct
outputs. Applying this at a popular input bounds the size of the net. -/
lemma upper [Fintype G] [Nonempty G] :
    (1 - 2/1000) * (Fintype.card G : ℝ) ≤ Fintype.card X := by
  have h := N.tracks
  unfold Tracks at h
  obtain ⟨a, ha⟩ := Likely.flip h
  rw [← card_univ]
  refine ha.card_le (fun g => N.f g a) univ (fun _ _ => mem_univ _) ?_
  rintro g k ⟨_, _, hg⟩ ⟨_, _, hk⟩ he
  rw [he] at hg
  exact N.sep g k ((hg.trans hk.symm).cancel_right.lt (by norm_num))

end Net
end
end EP713.Round
