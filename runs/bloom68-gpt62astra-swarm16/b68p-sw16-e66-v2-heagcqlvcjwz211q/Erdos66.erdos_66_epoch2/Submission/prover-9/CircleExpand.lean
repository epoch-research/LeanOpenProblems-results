import Submission.MarkedBounds

/-! # One-dimensional coefficients of a (possibly marked) tagged period

Use the ordinary scalar period with the first coordinate in the low block and second
coordinate in the high block. The membership tests in the circular coefficient are
literal single-cell digit tests, with explicit place values on both sides.
-/
namespace Erdos66.SyncedCarry.Marked
open Finset Cell
noncomputable section

/-- Flatten or split the two mixed-radix axes. -/
def joinAxis (r : ℕ) (x : DPoint) : ℕ := x.1+r*x.2
def splitAxis (r z : ℕ) : DPoint := (z%r,z/r)
@[simp] lemma join_split (r z : ℕ) : joinAxis r (splitAxis r z) = z := Nat.mod_add_div ..
@[simp] lemma split_join {r : ℕ} {z : DPoint} (h : z.1<r) : splitAxis r (joinAxis r z) = z := by
  simp [joinAxis,splitAxis,Nat.add_mul_div_left _ _ (show 0<r by omega),Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

lemma join_mem_bound {r s : ℕ} {a : DPoint} (h : a.1<r ∧ a.2<s) : joinAxis r a < r*s := radix_lt h.1 h.2

lemma split_bound {r s u : ℕ} (hu : u<r*s) : (splitAxis r u).1<r ∧ (splitAxis r u).2<s := by
  have hr : 0<r := by contrapose! hu; simp [show r=0 by omega]
  exact ⟨Nat.mod_lt _ hr, (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm r s] using hu)⟩

/-- Change variables between admissible pairs of axis digits and scalar residues. -/
lemma sum_axis {Y : Type*} [AddCommMonoid Y] {r s : ℕ} (A : Finset DPoint) (hA : Bounded r s A) (f : DPoint → Y) :
    ∑ a∈A, f a = ∑ u∈range (r*s), if splitAxis r u ∈ A then f (splitAxis r u) else 0 := by
  classical
  let enc := A.image (joinAxis r)
  have heq : (range (r*s)).filter (fun u ↦ splitAxis r u∈A) = enc := by
    ext u
    constructor
    · intro hu; obtain ⟨_,ha⟩ := mem_filter.mp hu; exact mem_image.mpr ⟨_,ha,join_split ..⟩
    · intro hu; obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_range.mpr (join_mem_bound (hA a ha)), (split_join (hA a ha).1).symm ▸ ha⟩
  rw [←sum_filter,heq]
  rw [show enc = A.image _ from rfl,sum_image]
  · apply sum_congr rfl; intro u hu; rw [split_join (hA u hu).1]
  · intro a ha b hb h; simpa only [split_join (hA a ha).1,split_join (hA b hb).1] using congrArg (splitAxis r) h

/-- Canonical complementary scalar residue, written on naturals to match the actual finite periodic tables. -/
def mate (q T x : ℕ) := (q+T-x)%q
lemma mate_lt {q T x : ℕ} (hq : 0<q) : mate q T x < q := Nat.mod_lt _ hq
lemma mate_iff {q T u v : ℕ} (hT : T<q) (hu : u<q) (hv : v<q) :
    (u+v)%q=T ↔ mate q T u=v := by
  have hq : 0<q := by omega
  unfold mate
  by_cases huv : u≤T
  · have h : q+T-u=q+(T-u) := by omega
    rw [h,Nat.add_mod_left,Nat.mod_eq_of_lt (show T-u<q by omega)]
    by_cases hs : u+v<q
    · rw [Nat.mod_eq_of_lt hs]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (show q+T-u<q by omega)]
    by_cases hs : u+v<q
    · rw [Nat.mod_eq_of_lt hs]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega

/-- For one operand's scalar residue, what the weighted full-period cyclic count counts. -/
def period (L : List Cell) := lowSize L*highSize L
def target (L : List Cell) := lowValue L+lowSize L*highValue L

def coeff (L : List Cell) (w : Charge) (u : ℕ) : ℕ :=
  let a := splitAxis (lowSize L) u
  let b := splitAxis (lowSize L) (mate (period L) (target L) u)
  if a ∈ leftSet L ∧ b ∈ rightSet L then w a b else 0

theorem wCircle_eq_sum_coeff (L : List Cell) (w : Charge) : wCircle L w = ∑ u∈range (period L), coeff L w u := by
  classical
  have ⟨hA,hB,hn,hm⟩ := bounds L
  let R := lowSize L
  let S := highSize L
  let q := period L
  let T := target L
  have hT : T<q := radix_lt hn hm
  have hq : 0<q := by omega
  rw [wCircle,sum_axis _ hA]
  change (∑ u∈range q, if splitAxis R u∈leftSet L then ∑ b∈rightSet L,
    w (splitAxis R u) b * bit ((joinAxis R (splitAxis R u) + joinAxis R b)%q=T) else 0) = _
  simp only [join_split]
  apply sum_congr rfl; intro u hu
  rw [mem_range] at hu
  by_cases hA' : splitAxis R u∈leftSet L
  · rw [if_pos hA',sum_axis (r:=R) (s:=S) _ hB]
    have hy := mate_lt (T:=T) (x:=u) hq
    change (∑ v∈range q, if splitAxis R v∈rightSet L then w (splitAxis R u) (splitAxis R v) *
      bit ((u+joinAxis R (splitAxis R v))%q=T) else 0) = _
    simp only [join_split]
    rw [sum_eq_single (mate q T u)]
    · have hh := (mate_iff hT hu hy).mpr rfl
      simp only [coeff]; change _ = if splitAxis R u∈_ ∧ splitAxis R (mate q T u)∈_ then _ else 0
      simp [bit,hh,hA']
      rfl
    · intro v hv hne; have hh := mt (mate_iff hT hu (mem_range.mp hv)).mp (Ne.symm hne); simp [bit,hh]
    · intro h; exact (h (mem_range.mpr hy)).elim
  · rw [if_neg hA']; simp [coeff,R] at hA' ⊢; tauto

/-- Digit-by-digit constraints for either side. -/
def assembled (sel : Cell → Finset DPoint) (L : List Cell) := L.foldr (fun d A ↦ join d.r d.s (sel d) A) {(0,0)}

def tests (sel : Cell → Finset DPoint) (L : List Cell) (x : DPoint) :=
  ∀ (P : List Cell) (d : Cell) (S : List Cell), L=P++d::S → extract P d x∈sel d

lemma mem_join {r s : ℕ} (hr : 0<r) (hs : 0<s) (A C : Finset DPoint) (hA : Bounded r s A) (z : DPoint) :
    z ∈ join r s A C ↔ residue r s z ∈ A ∧ quotient r s z∈C := by
  constructor
  · intro hz; obtain ⟨⟨a,c⟩,h,rfl⟩ := mem_image.mp hz; obtain ⟨ha,hc⟩ := mem_product.mp h
    simpa [residue,quotient,Nat.mod_eq_of_lt (hA a ha).1,Nat.mod_eq_of_lt (hA a ha).2,
      Nat.add_mul_div_left _ _ hr,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt (hA a ha).1,Nat.div_eq_of_lt (hA a ha).2] using And.intro ha hc
  · intro h; refine mem_image.mpr ⟨(residue r s z,quotient r s z),mem_product.mpr h,?_⟩
    exact Prod.ext (Nat.mod_add_div ..) (Nat.mod_add_div ..)

@[simp] lemma extract_nil (d : Cell) (z : DPoint) : extract [] d z = residue d.r d.s z := by simp [extract,lowSize,highSize,quotient]
@[simp] lemma extract_cons (h : Cell) (L : List Cell) (d : Cell) (z : DPoint) :
    extract (h::L) d z = extract L d (quotient h.r h.s z) := by
  simp only [extract,lowSize,highSize,List.map_cons,List.prod_cons,quotient,Nat.div_div_eq_div_mul]

lemma tests_cons (sel : Cell→Finset DPoint) (h : Cell) (L : List Cell) (z : DPoint) :
    tests sel (h::L) z ↔ residue h.r h.s z∈sel h ∧ tests sel L (quotient h.r h.s z) := by
  constructor
  · intro ht; refine ⟨by simpa using ht [] h L rfl,?_⟩
    intro P d S heq; simpa using ht (h::P) d S (by simp [heq])
  · rintro ⟨hh,ht⟩ (_|⟨h',P⟩) d S heq
    · cases heq; simpa using hh
    · obtain ⟨rfl,hL⟩ := List.cons.inj heq; simpa using ht P d S hL

theorem mem_assembled_iff (sel : Cell→Finset DPoint) (hb : ∀ d, Bounded d.r d.s (sel d)) (L : List Cell) (z : DPoint)
    (hz : z.1<lowSize L ∧ z.2<highSize L) : z∈assembled sel L ↔ tests sel L z := by
  induction L generalizing z with
  | nil =>
    simp only [lowSize,highSize,List.map_nil,List.prod_nil] at hz
    have h0 : z = (0,0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
    subst z
    simp [tests,assembled]
  | cons h L ih =>
    have hr : 0<h.r := Nat.zero_lt_of_lt h.hn
    have hs : 0<h.s := Nat.zero_lt_of_lt h.hm
    have hb' : (quotient h.r h.s z).1<lowSize L ∧ (quotient h.r h.s z).2<highSize L := by
      exact ⟨(split_bound (r:=h.r) hz.1).2,(split_bound (r:=h.s) hz.2).2⟩
    change z∈join h.r h.s (sel h) (assembled sel L) ↔ _
    rw [mem_join hr hs _ _ (hb h) z,ih _ hb',tests_cons]

lemma lowSize_append (P S : List Cell) : lowSize (P++S) = lowSize P*lowSize S := by simp [lowSize]
lemma highSize_append (P S : List Cell) : highSize (P++S) = highSize P*highSize S := by simp [highSize]
lemma extract_split (P : List Cell) (d : Cell) (S : List Cell) (u : ℕ) :
    extract P d (splitAxis (lowSize (P++d::S)) u) =
      (u/lowSize P %d.r,u/(lowSize (P++d::S)*highSize P) %d.s) := by
  have hdiv : (lowSize P*d.r) ∣ lowSize (P++d::S) := by
    use lowSize S; simp [lowSize,Nat.mul_assoc]
  apply Prod.ext
  · change u%lowSize _/lowSize P%d.r = u/lowSize P%d.r
    rw [←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd u hdiv, Nat.mod_mul_right_div_self]
  · exact congrArg (·%d.s) (Nat.div_div_eq_div_mul ..)

/-- Ordinary scalar digits of a paired slot, addressing both in the integer's radix
expansion. This is the form appropriate to compare to `World.port` and `World.radix.digit`. -/
def digitPair (R : ℕ) (P : List Cell) (d : Cell) (x : ℕ) : DPoint :=
  (x/lowSize P % d.r, x/(R*highSize P) % d.s)

lemma left_iff (L : List Cell) (u : ℕ) (hu : u<period L) :
    splitAxis (lowSize L) u ∈ leftSet L ↔
      ∀ (P : List Cell) (d : Cell) (S : List Cell), L=P++d::S → digitPair (lowSize L) P d u ∈ d.A := by
  change _ ∈ assembled Cell.A L ↔ _
  rw [mem_assembled_iff _ Cell.hA _ _ (split_bound hu)]
  constructor <;> intro h P d S heq <;> subst L
  · simpa [extract_split,digitPair] using h P d S rfl
  · simpa [extract_split,digitPair] using h P d S rfl

lemma right_iff (L : List Cell) (u : ℕ) (hu : u<period L) :
    splitAxis (lowSize L) u ∈ rightSet L ↔
      ∀ (P : List Cell) (d : Cell) (S : List Cell), L=P++d::S → digitPair (lowSize L) P d u ∈ d.B := by
  change _ ∈ assembled Cell.B L ↔ _
  rw [mem_assembled_iff _ Cell.hB _ _ (split_bound hu)]
  constructor <;> intro h P d S heq <;> subst L
  · simpa [extract_split,digitPair] using h P d S rfl
  · simpa [extract_split,digitPair] using h P d S rfl

end
end Erdos66.SyncedCarry.Marked
