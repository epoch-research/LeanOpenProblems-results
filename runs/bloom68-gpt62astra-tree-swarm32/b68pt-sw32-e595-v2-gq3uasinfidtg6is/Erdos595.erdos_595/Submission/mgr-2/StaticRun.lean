import Submission.StaticHost
import Submission.StaticRich
import Submission.StageChoice

/-! Coherent choices of rank histories. -/

namespace Erdos595.Static
open Erdos595.Sizes
universe u

variable {A I L J : Type u} [LinearOrder A] [LinearOrder I]

abbrev Trace (A I L J : Type u) [LT I] := A → Frame A I L J

def pointAt (f : Trace A I L J) (a : A) (k : L) (j : J) : Point A I L J :=
  ⟨a, fun b _ => f b, k, j⟩

def markAt (f : Trace A I L J) (a : A) (t : Tag I) (m : Master A I L) : Point A I L J :=
  pointAt f a (m a t.tgt) ((f a).phi (t,m))

def ray (c : Point A I L J → Point A I L J → ℕ) (f : Trace A I L J)
    (a : A) (t : Tag I) (m : Master A I L) (b : A) : ℕ :=
  c (pointAt f a (m a t.src) ((f a).phi (t,m))) (markAt f b t m)

def code (c : Point A I L J → Point A I L J → ℕ) (f : Trace A I L J) (upper : A)
    (m : Master A I L) : A → Tag I → A → ℕ :=
  fun a t b => if a ≤ upper ∧ b < a then ray c f a t m b else 0

def Active (f : Trace A I L J) (a : A) (m : Master A I L) : Prop :=
  ∀ b, b < a → m b = (f b).e

def TwinGood (c : Point A I L J → Point A I L J → ℕ) (f : Trace A I L J) (a : A) : Prop :=
  ∀ (k : L) (x y : Slot A I L) (b : A) (t : Tag I) (m : Master A I L), b < a →
    c (pointAt f a k ((f a).phi x)) (markAt f b t m) =
    c (pointAt f a k ((f a).phi y)) (markAt f b t m)

def Rich (c : Point A I L J → Point A I L J → ℕ) (f : Trace A I L J) (a : A) : Prop :=
  ∀ m, Active f a m → m a = (f a).e → ∀ i j : I,
    ∃ m', Active f a m' ∧ code c f a m' = code c f a m ∧ m' a j = m a i

private def SameThrough (f g : Trace A I L J) (a : A) : Prop :=
  (∀ b, b < a → f b = g b) ∧ (f a).phi = (g a).phi

variable {f g : Trace A I L J} {a b : A}

private lemma pointAt_eq (h : ∀ b, b < a → f b = g b) (k : L) (j : J) :
    pointAt f a k j = pointAt g a k j := by
  unfold pointAt
  congr 1
  funext b hb
  exact h b hb

private lemma markAt_eq (h : SameThrough f g a) (t : Tag I) (m : Master A I L) :
    markAt f a t m = markAt g a t m := by
  unfold markAt
  rw [h.2]
  apply pointAt_eq h.1

private lemma SameThrough.lower (h : SameThrough f g a) (hb : b ≤ a) : SameThrough f g b := by
  obtain h'|rfl := hb.lt_or_eq
  · exact ⟨fun d hd => h.1 _ (hd.trans h'), congrArg Frame.phi (h.1 b h')⟩
  · exact h

variable (c : Point A I L J → Point A I L J → ℕ)

private lemma code_eq (h : SameThrough f g a) (m : Master A I L) :
    code c f a m = code c g a m := by
  funext b t d
  by_cases hd : b ≤ a ∧ d < b
  · simp only [code, if_pos hd, ray]
    have hb := h.lower hd.1
    rw [hb.2, pointAt_eq hb.1, markAt_eq (hb.lower hd.2.le)]
  · simp only [code, if_neg hd]

private lemma active_eq (h : ∀ b, b < a → f b = g b) (m : Master A I L) :
    Active f a m = Active g a m := by
  apply propext
  constructor <;> intro hh b hb <;> simpa [h b hb] using hh b hb

private lemma twinGood_eq (h : SameThrough f g a) : TwinGood c f a = TwinGood c g a := by
  apply propext
  have he : ∀ (k:L) (x : Slot A I L),
      pointAt f a k ((f a).phi x) = pointAt g a k ((g a).phi x) := by
    intro k x; rw [h.2, pointAt_eq h.1]
  constructor <;> intro hg k x y b t m hb
  · simpa only [he, markAt_eq (h.lower hb.le)] using hg k x y b t m hb
  · rw [he, he, markAt_eq (h.lower hb.le)]
    exact hg k x y b t m hb

private lemma rich_congr (h : SameThrough f g a) (hk : (f a).e = (g a).e) : Rich c f a ↔ Rich c g a := by
  unfold Rich
  simp_rw [active_eq h.1, hk, code_eq c h]

theorem exists_run [WellFoundedLT A]
    (hL : ∀ F : L → ((A → Tag I → A → ℕ) → I → Prop), ∃ e : I ↪ L, ∀ i j, F (e i) = F (e j))
    (hJ : ∀ F : J → (L → A → Slot A I L → ℕ), ∃ p : Slot A I L ↪ J, ∀ i j, F (p i) = F (p j)) :
    ∃ f : Trace A I L J, ∀ a, TwinGood c f a ∧ Rich c f a := by
  classical
  obtain ⟨e₀, _⟩ := hL (fun _ _ _ => False)
  obtain ⟨p₀, _⟩ := hJ (fun _ _ _ _ => 0)
  let : Nonempty (Frame A I L J) := ⟨⟨e₀, p₀⟩⟩
  apply exists_stages (fun f a => TwinGood c f a ∧ Rich c f a)
  · intro f g a h
    have ha := h a le_rfl
    have hh : SameThrough f g a := ⟨fun b hb => h b hb.le, congrArg Frame.phi ha⟩
    rw [twinGood_eq c hh, rich_congr c hh (congrArg Frame.e ha)]
  · intro f a
    let prof (p : J) (k : L) (b : A) (s : Slot A I L) :=
      c (pointAt f a k p) (markAt f b s.1 s.2)
    obtain ⟨p, hp⟩ := hJ prof
    let g := Function.update f a (Frame.mk e₀ p)
    obtain ⟨e, he⟩ := exists_rich I L (Master A I L) (A → Tag I → A → ℕ) hL
      (Active g a) (code c g a) (fun m => m a)
    let z := Function.update f a (Frame.mk e p)
    have hza : z a = Frame.mk e p := Function.update_self ..
    have hga : g a = Frame.mk e₀ p := Function.update_self ..
    have hfz : ∀ b, b < a → f b = z b := by
      intro b hb; exact (Function.update_of_ne hb.ne ..).symm
    have hgz : SameThrough g z a := by
      constructor
      · intro b hb
        rw [show g b = f b from Function.update_of_ne hb.ne .., hfz b hb]
      · rw [hza, hga]
    refine ⟨Frame.mk e p, ?_, ?_⟩
    · change TwinGood c z a
      intro k x y b t m hb
      rw [hza]
      have hm : markAt f b t m = markAt z b t m := markAt_eq
        ⟨fun d hd => hfz d (hd.trans hb), congrArg Frame.phi (hfz b hb)⟩ t m
      have hh := congrFun (congrFun (congrFun (hp x y) k) b) (t,m)
      simpa only [prof, pointAt_eq hfz, hm] using hh
    · change Rich c z a
      intro m hm em i j
      rw [hza] at em
      obtain ⟨m', hm', hc, hk⟩ := he m (by rwa [active_eq hgz.1]) em i j
      exact ⟨m', (active_eq hgz.1 m') ▸ hm', (code_eq c hgz m').symm.trans (hc.trans (code_eq c hgz m)), hk⟩
end Erdos595.Static
