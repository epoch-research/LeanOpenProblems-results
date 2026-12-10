import Mathlib

/-! # Integer chart extraction without storing the prime-field target digits

A data lift is needed neither to check the two ordinary slot sums nor to cut the full
sites against interval endpoints. A paired root supplies one native wrap bit for each
slot, and three-valued data comparisons, in addition to its two colors. `T = D+W*cout`
is nonnegative; the incoming carry is added to the pads. No divisibility of `W` by
`h*p` or even by `h` is assumed in the slot formula.
-/
set_option autoImplicit false
namespace E66ChartDigits

/-- Site digit with repeat `r`, native data `x`, and low pad `u`. -/
def pack (h p r x u : ℕ) := u + h*(x+p*r)

/-- The part of an ordinary target retained in the public header. It deliberately
omits `(T/h)%p`. Make one of these for each outgoing carry. -/
def header (h p T : ℕ) := (T%h, T/(h*p))

/-- Public validity test once the hidden field equation has been checked by the root
lookup. The input `v` is the native wrap bit *from that same root*. -/
def accepts (h : ℕ) (H : ℕ × ℕ) (u u' cin r r' v : ℕ) : Prop :=
  (u+u'+cin)%h = H.1 ∧ r+r'+v = H.2

private theorem divMod_eq (a b k : ℕ) : a=b ↔ a%k=b%k ∧ a/k=b/k := by
  refine ⟨fun e ↦ by rw [e]; exact ⟨rfl,rfl⟩, ?_⟩
  rintro ⟨h₁,h₂⟩
  simpa only [Nat.mod_add_div] using congrArg₂ (fun i j : ℕ ↦ i+k*j) h₁ h₂

private theorem eq_inner {h L A T : ℕ} (hh : 0<h) :
    L+h*A=T ↔ L%h=T%h ∧ L/h+A=T/h := by
  rw [divMod_eq (L+h*A) T h,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hh]

/-- No branch colors can replace the middle residue condition, but the lookup in
`fiber` checks it. Conversely, the field equation alone need not give a slot pair:
`accepts` recovers exactly the missing ordinary information. -/
theorem slot_iff {h p : ℕ} (hh : 0<h) (hp : 0<p) (r r' x x' u u' cin T : ℕ) :
    pack h p r x u + pack h p r' x' u' + cin = T ↔
      let e := (u+u'+cin)/h
      (x+x'+e)%p = (T/h)%p ∧ accepts h (header h p T) u u' cin r r' ((x+x'+e)/p) := by
  dsimp only [pack,accepts,header]
  rw [show u+h*(x+p*r)+(u'+h*(x'+p*r'))+cin =
       u+u'+cin+h*(x+x'+p*(r+r')) by ring, eq_inner hh]
  rw [show (u+u'+cin)/h+(x+x'+p*(r+r')) = (x+x'+(u+u'+cin)/h)+p*(r+r') by omega,
    eq_inner hp,Nat.div_div_eq_div_mul, Nat.add_comm ((x+x'+(u+u'+cin)/h)/p)]
  tauto

/-- Both nested carries have only two values, including ties and small radices. -/
theorem bit_carry {b u v cin : ℕ} (hu : u<b) (hv : v<b) (hc : cin≤1) :
    (u+v+cin)/b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)

/-- The `ZMod` horizontal/vertical equation is precisely the hidden residue test. -/
theorem field_iff {p : ℕ} [NeZero p] (x y e Tdiv : ℕ) :
    (x+y+e)%p = Tdiv%p ↔ (x : ZMod p)+(y : ZMod p)=(Tdiv : ZMod p)-(e : ZMod p) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add, ← ZMod.val_natCast, ← ZMod.val_natCast]
  exact (ZMod.val_injective p).eq_iff

private theorem lt_join {b i j u v : ℕ} (hu : u < b) (hij : i<j) :
    u+b*i < v+b*j := calc
  _ < b+b*i := Nat.add_lt_add_right hu _
  _ = b*(i+1) := by ring
  _ ≤ b*j := Nat.mul_le_mul_left _ hij
  _ ≤ v+b*j := by omega

/-- Repeated application compares an entire chart word, even when chart boundaries
cut through an epoch or through a macro. Compare the macro quotient first. -/
theorem compare_join {b u v : ℕ} (hu : u<b) (hv : v<b) (i j : ℕ) :
    compare (u+b*i) (v+b*j) = (compare i j).then (compare u v) := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (lt_join hu h)]; rfl
  · rw [Nat.compare_eq_eq.mpr rfl,Ordering.eq_then]
    rcases lt_trichotomy u v with huv|rfl|hvu
    · rw [Nat.compare_eq_lt.mpr huv, Nat.compare_eq_lt.mpr (Nat.add_lt_add_right huv _)]
    · rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
    · rw [Nat.compare_eq_gt.mpr hvu, Nat.compare_eq_gt.mpr (Nat.add_lt_add_right hvu _)]
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (lt_join hv h)]; rfl

theorem compare_pack {h p x x' u u' : ℕ} (hu : u<h) (hu' : u'<h) (hx : x<p) (hx' : x'<p)
    (r r' : ℕ) : compare (pack h p r x u) (pack h p r' x' u') =
      ((compare r r').then (compare x x')).then (compare u u') := by
  rw [pack,pack,compare_join hu hu',compare_join hx hx']

theorem pack_digits (h p a : ℕ) : pack h p (a/(h*p)) (a/h%p) (a%h) = a := by
  simp only [pack,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

/-- The bound may depend on the target: only its pad/repeat and the row's three-valued
comparison against its native data affect this test. Also valid for the cutoff `W`
of a truncated last repeat. -/
theorem compare_cut {h p x u : ℕ} (hu : u<h) (hx : x<p) (r a : ℕ) :
    compare (pack h p r x u) a = ((compare r (a/(h*p))).then (compare x (a/h%p))).then
       (compare u (a%h)) := by
  conv_lhs => rhs; rw [← pack_digits h p a]
  exact compare_pack hu (Nat.mod_lt _ (by omega)) hx (Nat.mod_lt _ (by omega)) _ _

/-- Fine macro index on a larger chart: the within-chart high block is completely
known in the volatile sector. This is not `floor(a/Qbig)`, nor a guessed affine
reflection of the two *unequal* epoch macro indices. -/
theorem fine_index (a q P : ℕ) : a/q = a/(q*P)*P + (a%(q*P))/q := by
  rw [Nat.mod_mul_right_div_self,← Nat.div_div_eq_div_mul,Nat.div_add_mod']

/-- Recover the opposite endpoint's gate or predecessor tag at *any divisor* of the
common wide tag guard. The subtraction is modular even at a borrow. -/
theorem reflected_tag {a b n m M : ℕ} [NeZero M] (hs : a+b=n) (hm : m∣M) :
    (((n : ZMod M)-(a%M : ℕ)).val)%m = b%m := by
  subst n
  simp only [Nat.cast_add,ZMod.natCast_mod,add_sub_cancel_left,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hm]

/-- Both endpoint interval tests and strict original-site orientation must be made in
the decoder; they are not properties of an ordering of the two coin identifiers. -/
theorem clip_iff {a b n L U L' U' : ℕ} (hs : a+b=n) :
    (L≤a ∧ a<U ∧ L'≤n-a ∧ n-a<U' ∧ a<n-a) ↔
    (L≤a ∧ a<U ∧ L'≤b ∧ b<U' ∧ a<b) := by omega

end E66ChartDigits
