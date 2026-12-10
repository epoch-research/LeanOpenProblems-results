import FormalConjecturesUtil

/-!
# A mixed-radix scalar port read from a low raw prefix

Given the low exterior of the target and the entire first tag, there are only four
possible complementary tags. The two undetermined bits are the carries on either
side of the scalar. This is independent of the tag alphabet size.
-/

namespace Erdos66.TagPort

/-- A scalar place (usually one of two old base-prime digits inside a field chunk). -/
structure Port where
  place : ℕ
  rad : ℕ
  place_pos : 0 < place
  rad_pos : 0 < rad

/-- Literal scalar read before decoding the curvature and shift labels. -/
def Port.read (P : Port) (x : ℕ) : ℕ := x / P.place % P.rad

lemma Port.read_mod (P : Port) {B : ℕ} (h : P.place * P.rad ∣ B) (x : ℕ) :
    P.read (x%B) = P.read x := by
  simp only [Port.read, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h]

/-- Extract the two ordinary digit carries at this place from any integer representation. -/
lemma Port.carries (P : Port) {x y n : ℕ} (h : x + y = n) : ∃ i o : Fin 2,
    P.read x + P.read y + (i : ℕ) = P.read n + P.rad * (o : ℕ) := by
  let ci : Fin 2 := if P.place ≤ x%P.place + y%P.place then 1 else 0
  have hc : ((ci : Fin 2) : ℕ) = if P.place ≤ x%P.place+y%P.place then 1 else 0 := by
    simp only [ci]; split <;> rfl
  have he : P.read n = (P.read x + P.read y + (ci : ℕ)) % P.rad := by
    simp only [Port.read, ← h, Nat.add_div P.place_pos, hc]
    rw [← Nat.mod_add_mod _ P.rad, Nat.add_mod (x/P.place) (y/P.place) P.rad,
      Nat.mod_add_mod]
  have hx := Nat.mod_lt (x / P.place) P.rad_pos
  have hy := Nat.mod_lt (y / P.place) P.rad_pos
  change P.read x < P.rad at hx
  change P.read y < P.rad at hy
  by_cases hsmall : P.read x+P.read y+(ci : ℕ) < P.rad
  · exact ⟨ci,0, by simpa [Nat.mod_eq_of_lt hsmall] using he.symm⟩
  · refine ⟨ci,1,?_⟩
    have hi := ci.isLt
    rw [he,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Fin.val_one,Nat.mul_one]
    omega

/-- The actual combined tag for a scalar port (the alphabet size may be composite). -/
def Port.tag (P : Port) (M : ℕ) [NeZero M] (x : ℕ) : Fin M := Fin.ofNat M (P.read x)

/-- Partner tag, as a function of the exterior target, left label and the two raw carries. -/
def Port.mate (P : Port) (M : ℕ) [NeZero M] (ext : ℕ) (left : Fin M) (i o : Fin 2) : Fin M :=
  let t : ZMod M := (P.read ext : ZMod M) + (P.rad : ZMod M) * (o : ℕ) - (i : ℕ) - (left : ℕ)
  ⟨t.val, t.val_lt⟩

/-- Four partner choices suffice for any *represented* pair; the exterior field element is
computed using only the low target summary, and need not be recorded separately. -/
lemma Port.exists_mate (P : Port) (M : ℕ) [NeZero M] {B x y n : ℕ}
    (h : x+y=n) (hB : P.place * P.rad ∣ B) :
    ∃ i o : Fin 2, P.tag M y = P.mate M (n%B) (P.tag M x) i o := by
  obtain ⟨i,o,he⟩ := P.carries h
  refine ⟨i,o, Fin.ext ?_⟩
  simp only [Port.tag, Port.mate, Fin.val_ofNat, P.read_mod hB, ZMod.natCast_mod]
  rw [← ZMod.val_natCast]
  congr 1
  have hc := congrArg (fun a : ℕ ↦ (a : ZMod M)) he
  push_cast at hc
  linear_combination hc

end Erdos66.TagPort
