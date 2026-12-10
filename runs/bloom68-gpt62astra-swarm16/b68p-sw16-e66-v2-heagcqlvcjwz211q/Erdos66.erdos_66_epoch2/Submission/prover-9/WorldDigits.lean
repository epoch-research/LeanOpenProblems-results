import Submission.E66World
import Submission.TaggedMean

/-! # Positional digit interfaces for synchronized raw/field period counting

The low slots are the literal `p`-ary halves of the square radices; the upper slots
are radices `p²` only on the joint active interval, and are formally `1` elsewhere.
-/
namespace Erdos66.WorldDigits
open Finset Window SyncedCarry
noncomputable section

/-- Weight of the scalar base-`p` digit used as a tag for field `j`. -/
def place (G : World) (j : ℕ) := G.P (j/2) * G.p (j/2) ^ (j%2)

lemma place_succ (G : World) (j : ℕ) : place G (j+1) = place G j*G.p (j/2) := by
  by_cases he : j%2=0
  · have h₁ : (j+1)/2=j/2 := by omega
    have h₂ : (j+1)%2=1 := by omega
    simp [place,h₁,h₂,he]
  · have h₀ : j%2=1 := by omega
    have h₁ : (j+1)/2=j/2+1 := by omega
    have h₂ : (j+1)%2=0 := by omega
    simp only [place,h₁,h₂,h₀,pow_zero,pow_one,mul_one,G.radix.period_succ]
    change _*(G.p _ ^2)=(_*_)*_; ring

/-- Scalar digit word below both lower cuts. -/
def scalar (G : World) : Radix where
  base j := G.p (j/2)
  pos j := by have := (G.D (j/2)).hp; change 0<(G.D (j/2)).p; omega

lemma scalar_period (G : World) (j : ℕ) : (scalar G).period j = place G j := by
  induction j with
  | zero => simp [place,Radix.period,Radix.width,scalar]
  | succ j ih => rw [(scalar G).period_succ,ih,place_succ]; rfl

lemma scalar_even (G : World) (j : ℕ) : (scalar G).period (2*j) = G.P j := by
  simp [scalar_period,place]

lemma scalar_digit (G : World) (j x : ℕ) : (scalar G).digit x j = G.port x j := by
  rw [Radix.digit,scalar_period]; rfl

lemma digit_mod_of_dvd {r a M : ℕ} (h : a*r ∣ M) (x : ℕ) :
    (x%M)/a%r = x/a%r := by
  rw [← Nat.mod_mul_right_div_self (x%M) a r, Nat.mod_mod_of_dvd _ h,Nat.mod_mul_right_div_self]

lemma port_mod (G : World) {j k : ℕ} (hjk : j/2<k) (x : ℕ) : G.port (x%G.P k) j = G.port x j := by
  apply digit_mod_of_dvd
  change place G j * G.p (j/2) ∣ G.P k
  rw [← place_succ, ← scalar_period, ← scalar_even G k]
  exact (scalar G).period_dvd (by omega)

lemma digit_mod (G : World) {j k : ℕ} (hjk : j<k) (x : ℕ) : G.digit (x%G.P k) j = G.digit x j := by
  apply digit_mod_of_dvd
  rw [←G.radix.period_succ]
  exact G.radix.period_dvd (by omega)

/-- Untrimmed acceptance test referring to the literal raw tag slot of each field,
with only the era `i` (and not the whole raw context) prescribed. -/
def passes (G : World) (i x : ℕ) : Prop :=
  ∀j∈G.activeSlots i, G.digit x j ∈ (G.D j).raw ((G.D j).tag (G.port x j))

lemma passes_of_ctx (G : World) (x : ℕ) (hj : ∀ j∈G.activeSlots (G.ctx x).era, j/2<G.lo (G.ctx x).era) :
    G.passes (G.ctx x) x ↔ passes G (G.ctx x).era x := by
  apply forall_congr'; intro j; apply forall_congr'; intro h
  change _∈(G.D j).raw ((G.D j).tag (G.port (x % G.P (G.lo (G.ctx x).era)) j)) ↔ _
  rw [port_mod G (hj j h)]

lemma passes_mod (G : World) {i k : ℕ} (hk : G.hi i ≤ k) (x : ℕ) :
    passes G i (x%G.P k) ↔ passes G i x := by
  apply forall_congr'; intro j; apply forall_congr'; intro h
  have h' := (mem_Ico.mp h).2.trans_le hk
  rw [digit_mod G h', port_mod G (by omega)]

/-- Upper words constrained to a single interval of fields. Outside this range the cells
contain a harmless one-point high digit. -/
def upper (G : World) (l h : ℕ) : Radix where
  base j := if j∈Ico l h then G.p j^2 else 1
  pos j := by split <;> first | exact G.radix.pos j | decide

lemma upper_period (G : World) {l h : ℕ} (hlh : l≤h) (j : ℕ) :
    G.P l * (upper G l h).period j = G.P (min (max j l) h) := by
  induction j with
  | zero => simp [Radix.period, Radix.width,min_eq_left hlh]
  | succ j ih =>
    rw [(upper G l h).period_succ,←mul_assoc,ih]
    by_cases hj : j<l
    · simp [upper,not_le.mpr hj,max_eq_right hj.le,max_eq_right (show j+1≤l by omega)]
    by_cases hj' : j<h
    · have hl : l≤j := by omega
      have h₁ : j+1≤h := by omega
      have h₂ : l≤j+1 := by omega
      simp only [upper,mem_Ico,hl,hj',and_self,↓reduceIte,max_eq_left hl,min_eq_left hj'.le,max_eq_left h₂,min_eq_left h₁]
      exact (G.radix.period_succ j).symm
    · have hl : l ≤ j := by omega
      have h₁ : h≤j := by omega
      have h₂ : l≤j+1 := by omega
      have h₃ : h≤j+1 := by omega
      simp [upper,hl, hj',h₁,h₂,h₃]

lemma upper_end (G : World) {l h u : ℕ} (hlh : l≤h) (hhu : h≤u) :
    G.P l * (upper G l h).period u = G.P h := by
  rw [upper_period G hlh, min_eq_right (hhu.trans (le_max_left ..))]

lemma upper_digit_on (G : World) {l h j : ℕ} (hj : j∈Ico l h) (x : ℕ) :
    (upper G l h).digit (x/G.P l) j = G.digit x j := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp hj
  rw [Radix.digit,Nat.div_div_eq_div_mul,upper_period G (hl.trans hh.le),max_eq_left hl,min_eq_left hh.le]
  change (x/G.P j % (if j∈Ico l h then _ else _)) = _
  rw [if_pos hj]; rfl

lemma upper_digit_off (G : World) {l h j : ℕ} (hj : j∉Ico l h) (x : ℕ) :
    (upper G l h).digit x j = 0  := by
  change _ % (if j∈Ico l h then _ else 1) = 0
  rw [if_neg hj,Nat.mod_one]


/-- Portion of an integer along one axis between two slot boundaries. -/
def portion (b : Radix) (x t k : ℕ) := x/b.period t % b.width t k

lemma portion_zero (b : Radix) (x t : ℕ) : portion b x t 0 = 0 := by
  simp [portion,b.width_zero,Nat.mod_one]

lemma portion_low (b : Radix) (x t k : ℕ) : portion b x t (k+1)%b.base t = b.digit x t := by
  rw [portion,b.width_succ,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]; rfl

lemma portion_high (b : Radix) (x t k : ℕ) : portion b x t (k+1)/b.base t = portion b x (t+1) k := by
  rw [portion,portion,b.width_succ,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,b.period_succ]

lemma portion_succ (b : Radix) (x t k : ℕ) : portion b x t (k+1) = b.digit x t + b.base t * portion b x (t+1) k := by
  rw [← portion_low b x t k, ← portion_high b x t k,Nat.mod_add_div]

lemma mem_join {r s : ℕ} (hr : 0<r) (hs : 0<s) (A C : Finset DPoint) (hA : Bounded r s A)
    (x y : ℕ) : (x,y)∈join r s A C ↔ (x%r,y%s)∈A ∧ (x/r,y/s)∈C := by
  constructor
  · intro h; obtain ⟨⟨a,c⟩,hp,e⟩ := mem_image.mp h
    obtain ⟨ha,hc⟩ := mem_product.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hA _ ha).1, Nat.mod_eq_of_lt (hA _ ha).2,
      Nat.add_mul_div_left _ _ hr,Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt (hA _ ha).1,
      Nat.div_eq_of_lt (hA _ ha).2] using And.intro ha hc
  · rintro ⟨hl,hh⟩
    exact mem_image.mpr ⟨((x%r,y%s),x/r,y/s),mem_product.mpr ⟨hl,hh⟩,Prod.ext (Nat.mod_add_div ..) (Nat.mod_add_div ..)⟩

/-- Word of consecutive paired cells, not necessarily starting at the origin. -/
def word (q : ℕ→Cell) (t k : ℕ) := (List.range' t k).map q

lemma word_zero (q : ℕ→Cell) (t : ℕ) : word q t 0 = [] := rfl
lemma word_succ (q : ℕ→Cell) (t k : ℕ) : word q t (k+1) = q t :: word q (t+1) k := by simp [word,List.range'_succ]

/-- Either one of the operand supports, or any other choice of bounded paired mask. -/
def support (M : Cell→Finset DPoint) (L : List Cell) : Finset DPoint :=
  L.foldr (fun d A ↦ join d.r d.s (M d) A) {(0,0)}

section Word
variable (q : ℕ→Cell) (R S : Radix) (hr : ∀ j, (q j).r=R.base j) (hs : ∀ j, (q j).s=S.base j)
include hr hs

lemma sizes (t k : ℕ) : Cell.lowSize (word q t k) = R.width t k ∧
    Cell.highSize (word q t k) = S.width t k := by
  induction k generalizing t with
  | zero => simp [word_zero,Cell.lowSize,Cell.highSize,Radix.width_zero]
  | succ k ih =>
    rw [word_succ,R.width_succ,S.width_succ]
    change (q t).r * Cell.lowSize _ = _ ∧ (q t).s * Cell.highSize _ = _
    rw [hr t,hs t,(ih (t+1)).1,(ih (t+1)).2]; simp

lemma values (x y : ℕ) (hn : ∀j,(q j).n=R.digit x j) (hm : ∀j,(q j).m=S.digit y j)
    (t k : ℕ) : Cell.lowValue (word q t k) = portion R x t k ∧ Cell.highValue (word q t k) = portion S y t k := by
  induction k generalizing t with
  | zero => simp [word_zero,Cell.lowValue,Cell.highValue,portion_zero]
  | succ k ih =>
    rw [word_succ,portion_succ,portion_succ]
    change (q t).n + (q t).r * Cell.lowValue _ = _ ∧ (q t).m + (q t).s * Cell.highValue _ = _
    rw [hr t,hs t,hn t,hm t,(ih (t+1)).1,(ih (t+1)).2]; simp

lemma support_iff (M : Cell→Finset DPoint) (hM : ∀d,Bounded d.r d.s (M d)) (t k x y : ℕ) :
    (portion R x t k,portion S y t k)∈support M (word q t k) ↔
      ∀ j, t≤j → j<t+k → (R.digit x j,S.digit y j) ∈ M (q j) := by
  induction k generalizing t with
  | zero => simp [word_zero,support, portion_zero]; omega
  | succ k ih =>
    rw [word_succ]
    change (_,_)∈join _ _ (M (q t)) (support M (word q (t+1) k)) ↔ _
    rw [mem_join (Nat.zero_lt_of_lt (q t).hn) (Nat.zero_lt_of_lt (q t).hm) _ _ (hM _) _ _, hr t, hs t,
      portion_low,portion_low,portion_high,portion_high,ih]
    constructor
    · rintro ⟨hu,hv⟩ j hj hj'; by_cases h:j=t
      · subst j; exact hu
      · exact hv _ (by omega) (by omega)
    · intro h; exact ⟨h t le_rfl (by omega),fun j hj hj' ↦ h j (by omega) (by omega)⟩

end Word

end
end Erdos66.WorldDigits
