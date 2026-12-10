import Submission.CoarseKernel
/-! # Common exterior cuts for nearby rolling stages -/
namespace Erdos66.Coarse
open Finset

open scoped Classical
/-- Low common prefix length `lo`, high common suffix starting at place `hi`, and
radix `cap` for the high portion. All chart representatives always lie below `hi*cap`. -/
structure Exterior where
  lo : ℕ
  hi : ℕ
  cap : ℕ
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  cap_pos : 0 < cap

def Exterior.coord (s : Exterior) (b : Bool) : Coord :=
  if b then ⟨s.hi, s.cap, s.hi_pos, s.cap_pos⟩ else ⟨1, s.lo, by decide, s.lo_pos⟩

lemma Exterior.read_false (s : Exterior) (n : ℕ) : ((read s.coord n) false).val = n%s.lo := by
  simp [read, Exterior.coord, Coord.get]

lemma Exterior.read_true (s : Exterior) (n : ℕ) : ((read s.coord n) true).val = n/s.hi%s.cap := by
  simp [read, Exterior.coord, Coord.get]

lemma Exterior.card_key (s : Exterior) : Fintype.card (Key s.coord) = s.lo * s.cap := by
  calc Fintype.card (Key s.coord) = ∏ i : Bool, Fintype.card (Fin (s.coord i).radix) :=
         @Fintype.card_pi Bool (fun i => Fin (s.coord i).radix) instDecidableEqBool _ _
       _ = _ := by
         simp_rw [Fintype.card_fin]
         rw [Fintype.prod_bool]; simp [Exterior.coord, Nat.mul_comm]

/-- The only unmatched data within the prefix/suffix are two extra digits of
radices `loExt` and `hiExt`. The local bottom/top cut is at
`place_lo = s.lo*loExt` and `place_hi=hiPlace`. -/
structure Cut (s : Exterior) where
  loExt : ℕ
  hiPlace : ℕ
  hiExt : ℕ
  loExt_pos : 0 < loExt
  hiPlace_pos : 0 < hiPlace
  hiExt_pos : 0 < hiExt
  top_eq : hiPlace * hiExt = s.hi

namespace Cut
variable {s : Exterior}
def extra (u : Cut s) (a : ℕ) : Fin u.loExt × Fin u.hiExt :=
  (⟨a / s.lo % u.loExt, Nat.mod_lt _ u.loExt_pos⟩,
    ⟨a / u.hiPlace % u.hiExt, Nat.mod_lt _ u.hiExt_pos⟩)

lemma shared_eq (u : Cut s) {a b : ℕ}
    (bot : a % (s.lo*u.loExt) = b % (s.lo*u.loExt))
    (top : a / u.hiPlace = b / u.hiPlace) : read s.coord a = read s.coord b := by
  funext i; apply Fin.ext; cases i
  · simp only [Exterior.read_false]
    simpa using congrArg (· % s.lo) bot
  · simp only [Exterior.read_true, ← u.top_eq, ← Nat.div_div_eq_div_mul, top]

lemma eq_bottom_top (u : Cut s) {a b : ℕ} (ha : a < s.hi*s.cap) (hb : b < s.hi*s.cap)
    (hs : read s.coord a = read s.coord b) (he : u.extra a = u.extra b) :
    a % (s.lo*u.loExt) = b % (s.lo*u.loExt) ∧ a / u.hiPlace = b / u.hiPlace := by
  have hh := congrArg Fin.val (congrFun hs true)
  have hl := congrArg Fin.val (congrFun hs false)
  rw [Exterior.read_true, Exterior.read_true, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul s.hi_pos).2 (by simpa [mul_comm] using ha)),
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul s.hi_pos).2 (by simpa [mul_comm] using hb))] at hh
  rw [Exterior.read_false, Exterior.read_false] at hl
  have hbt : a/s.lo % u.loExt = b/s.lo % u.loExt := congrArg (fun p : Fin u.loExt × Fin u.hiExt => p.1.val) he
  have htp : a/u.hiPlace % u.hiExt = b/u.hiPlace % u.hiExt := congrArg (fun p : Fin u.loExt × Fin u.hiExt => p.2.val) he
  constructor
  · simp only [Nat.mod_mul, hl, hbt]
  · rw [← u.top_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hh
    conv_lhs => rw [← Nat.mod_add_div (a/u.hiPlace) u.hiExt]
    rw [htp, hh, Nat.mod_add_div]

variable {V : Type*} [Fintype V] {T : Type*} [Fintype T]

/-- The key vertices `V` of one fixed stage may be represented by arbitrary points
`rep v` of that key. Only their common visible data enter the coarse relation;
unmatched prefix/suffix factors and all interior labels are packed in the final
factor `T`. This supergraph is independent of the target digits on the core. -/
theorem neighbors_le (u : Cut s) (rep : V → ℕ) (hr : ∀ v, rep v < s.hi * s.cap)
    (color : V → T) (inj : ∀ v w, rep v % (s.lo*u.loExt) = rep w % (s.lo*u.loExt) →
      rep v / u.hiPlace = rep w / u.hiPlace → color v = color w → v = w)
    (t x : Key s.coord) :
    Fintype.card {v : V // Edge t x (read s.coord (rep v))} ≤
      4 * (u.loExt * u.hiExt * Fintype.card T) := by
  let tag (v : V) := (u.extra (rep v), color v)
  have hinj : Function.Injective (fun v => (read s.coord (rep v), tag v)) := by
    intro v w h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    obtain ⟨bot,top⟩ := u.eq_bottom_top (hr v) (hr w) h1 (congrArg Prod.fst h2)
    exact inj v w bot top (congrArg Prod.snd h2)
  have e := degree_le (fun v => read s.coord (rep v)) tag hinj t x
  simpa using e

theorem vertices_le (u : Cut s) (rep : V → ℕ) (hr : ∀ v, rep v < s.hi*s.cap)
    (color : V → T) (inj : ∀ v w, rep v % (s.lo*u.loExt) = rep w % (s.lo*u.loExt) →
      rep v / u.hiPlace = rep w / u.hiPlace → color v = color w → v=w) :
    Fintype.card V ≤ (s.lo*s.cap) * (u.loExt*u.hiExt * Fintype.card T) := by
  let enc (v : V) := (read s.coord (rep v), (u.extra (rep v),color v))
  have h : Function.Injective enc := by
    intro v w hvw
    obtain ⟨hb,ht⟩ := u.eq_bottom_top (hr v) (hr w) (congrArg Prod.fst hvw)
      (congrArg Prod.fst (congrArg Prod.snd hvw))
    exact inj v w hb ht (congrArg Prod.snd (congrArg Prod.snd hvw))
  simpa [s.card_key] using Fintype.card_le_of_injective enc h
end Cut

/-- Choose each visible label in its own finset of allowed *label codes*, whose
size may be much smaller than the largest code plus one (e.g. when hashes use offsets). -/
noncomputable def restrictLabel {κ : Type*} {I : Finset κ} {B : κ → Finset ℕ}
    (f : κ → ℕ) (hf : ∀ j ∈ I, f j ∈ B j) : (j : ↥I) → ↥(B j.1) :=
  fun ⟨j,hj⟩ => ⟨f j, hf j hj⟩

theorem restrictLabel_ext {κ : Type*} {I : Finset κ} {B : κ → Finset ℕ}
    {f g : κ → ℕ} {hf : ∀ j ∈ I, f j ∈ B j} {hg : ∀ j ∈ I, g j ∈ B j}
    (hf0 : ∀ j ∉ I, f j = 0) (hg0 : ∀ j ∉ I, g j = 0)
    (h : restrictLabel f hf = restrictLabel g hg) : f = g := by
  funext j; by_cases hj : j ∈ I
  · exact congrArg Subtype.val (congrFun h ⟨j,hj⟩)
  · rw [hf0 j hj, hg0 j hj]

lemma card_restrictLabel {κ : Type*} [DecidableEq κ] (I : Finset κ) (B : κ → Finset ℕ) :
    Fintype.card ((j : ↥I) → ↥(B j.1)) = ∏ j ∈ I, (B j).card := by
  classical
  rw [Fintype.card_pi]; simp only [Fintype.card_coe]; exact Finset.prod_attach I (fun j => (B j).card)

end Erdos66.Coarse
