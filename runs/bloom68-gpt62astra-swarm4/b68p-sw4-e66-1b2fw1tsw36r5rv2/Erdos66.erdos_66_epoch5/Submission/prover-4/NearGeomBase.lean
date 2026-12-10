import Submission.SeamCell

/-! Physical carry arithmetic and the graph of actual ordered representations. -/
noncomputable section
namespace Erdos66.Geom
open Finset

/-- Binary carry entering physical (or tag) digit `f`, from the actual lower limbs. -/
def carry (q : ℕ → ℕ) (f : ℕ) (z : ℕ × ℕ) : ℕ :=
  (z.1 % P q f + z.2 % P q f) / P q f

def pref (q : ℕ → ℕ) (f : ℕ) (z : ℕ × ℕ) := (z.1 % P q f, z.2 % P q f)
def digs (q : ℕ → ℕ) (f : ℕ) (z : ℕ × ℕ) := (digit q f z.1, digit q f z.2)

lemma mod_P_succ (q : ℕ → ℕ) (f a : ℕ) : a % P q (f+1) = a % P q f + P q f * digit q f a := by
  rw [P_succ]; exact Nat.mod_mul

lemma digit_eq_of_mod {q : ℕ → ℕ} {f a b D : ℕ} (hd : P q (f+1) ∣ D)
    (he : a % D = b % D) : digit q f a = digit q f b := by
  have h := Nat.ModEq.of_dvd hd (show a ≡ b [MOD D] from he)
  simpa [digit, P_succ, Nat.mod_mul_right_div_self] using congrArg (· / P q f) (show a % P q (f+1) = _ from h)

lemma div_eq_of_dvd {x y D Q : ℕ} (h : D ∣ Q) (e : x/D = y/D) : x/Q = y/Q := by
  obtain ⟨u,rfl⟩ := h; simp only [←Nat.div_div_eq_div_mul,e]

lemma digit_eq_of_div {q : ℕ → ℕ} {f g a b : ℕ} (h : f ≤ g)
    (he : a / P q f = b / P q f) : digit q g a = digit q g b :=
  congrArg (· % q g) (div_eq_of_dvd (P_dvd h) he)

lemma carry_le_one {q : ℕ → ℕ} (h : ∀ f, 0 < q f) (f : ℕ) (z : ℕ × ℕ) : carry q f z ≤ 1 := by
  have hp := P_pos h f
  have ha := Nat.mod_lt z.1 hp
  have hb := Nat.mod_lt z.2 hp
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))

lemma sum_div (a b D : ℕ) (hD : 0 < D) :
    (a+b)/D = a/D + b/D + (a%D+b%D)/D := by
  have e : a+b = (a%D+b%D) + D*(a/D+b/D) := by
    calc _ = (a%D + D*(a/D)) + (b%D+D*(b/D)) := by simp only [Nat.mod_add_div]
         _ = _ := by ring
  conv_lhs => rw [e,Nat.add_mul_div_left _ _ hD]
  omega

lemma digit_carry {q : ℕ → ℕ} (hq : ∀ f, 0 < q f) {f a b n : ℕ} (hs : a+b=n) :
    digit q f a + digit q f b + carry q f (a,b) =
      digit q f n + q f * carry q (f+1) (a,b) := by
  subst n
  let D := P q f
  let m := q f
  have aux (x) : x/D = digit q f x + m*(x / P q (f+1)) := by
    simpa only [digit,P_succ,←Nat.div_div_eq_div_mul,D,m] using (Nat.mod_add_div (x/D) m).symm
  have e₁ : (a+b)/D = a/D + b/D + carry q f (a,b) := sum_div _ _ _ (P_pos hq _)
  have e₂ : (a+b)/P q (f+1) = a/P q (f+1) + b/P q (f+1) + carry q (f+1) (a,b) :=
    sum_div _ _ _ (P_pos hq _)
  rw [aux (a+b),aux a,aux b,e₂] at e₁
  change _ = _ + m * _
  linarith only [e₁]

lemma digit_mod {q : ℕ → ℕ} (hq : ∀ f, 0 < q f) {f a b n : ℕ} (hs : a+b=n) :
    (digit q f a + digit q f b + carry q f (a,b)) % q f = digit q f n := by
  rw [digit_carry hq hs]; simp [digit]

lemma digit_out {q : ℕ → ℕ} (hq : ∀ f, 0 < q f) {f a b n : ℕ} (hs : a+b=n) :
    (digit q f a + digit q f b + carry q f (a,b)) / q f = carry q (f+1) (a,b) := by
  rw [digit_carry hq hs, Nat.add_mul_div_left _ _ (hq _),Nat.div_eq_of_lt (show digit q f n < q f from Nat.mod_lt _ (hq f)),zero_add]

namespace Layout
variable (A : Layout)

def Active (t f : ℕ) := A.lo t ≤ f ∧ f < A.hi t
def Common (s t f : ℕ) := A.Active s f ∧ A.Active t f

def edges (s t n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (antidiagonal n).filter fun z =>
    A.stage z.1 = s ∧ A.stage z.2 = t ∧ A.liveAt s z.1 ∧ A.liveAt t z.2

@[simp] lemma mem_edges {s t n : ℕ} {z : ℕ × ℕ} : z ∈ A.edges s t n ↔
    z.1+z.2=n ∧ A.stage z.1=s ∧ A.stage z.2=t ∧ A.liveAt s z.1 ∧ A.liveAt t z.2 := by
  classical simp [edges]

def regularAt (f n : ℕ) (z : ℕ × ℕ) : Prop :=
  A.reg f (digit A.K f z.1) (digit A.K f z.2) (digit A.M f n) (carry A.M f z)
    (A.code f (digit A.K f z.1) (digit A.M f z.1))

/-- Both orientations must pass, at the actual incoming carry. -/
def Good (s t n : ℕ) (z : ℕ × ℕ) : Prop := ∀ f, A.Common s t f →
  A.regularAt f n z ∧ A.regularAt f n z.swap

def goodEdges (s t n : ℕ) : Finset (ℕ × ℕ) := by classical exact (A.edges s t n).filter (A.Good s t n)

@[simp] lemma mem_goodEdges {s t n : ℕ} {z : ℕ × ℕ} : z ∈ A.goodEdges s t n ↔
    z ∈ A.edges s t n ∧ A.Good s t n z := by classical simp [goodEdges]

/-- No monotonicity or global information on other stages is required. -/
structure Near (s t : ℕ) : Prop where
  ws : A.lo s ≤ A.hi s
  wt : A.lo t ≤ A.hi t
  ls : A.lo s ≤ A.lo t+1
  lt' : A.lo t ≤ A.lo s+1
  hs : A.hi s ≤ A.hi t+1
  ht : A.hi t ≤ A.hi s+1
  tags : P A.K (max (A.hi s) (A.hi t)) ∣ P A.M (min (A.lo s) (A.lo t))

variable {A} {s t : ℕ}
lemma Near.symm (h : A.Near s t) : A.Near t s :=
  ⟨h.wt,h.ws,h.lt',h.ls,h.ht,h.hs,by simpa only [max_comm,min_comm] using h.tags⟩

lemma Near.hidden_common (h : A.Near s t) {f : ℕ} (hl : A.lowEd s ≤ f) (hr : f < A.highEd s) :
    A.Common s t f := by
  obtain ⟨ws,wt,ls,lt',hs,ht,_⟩ := h
  unfold lowEd highEd at *; unfold Common Active; omega

lemma Near.hidden_count (h : A.Near s t) : A.highEd s - A.lowEd s ≤
    min (A.hi s) (A.hi t) - max (A.lo s) (A.lo t) := by
  obtain ⟨ws,wt,ls,lt',hs,ht,_⟩ := h
  unfold lowEd highEd; omega

lemma Near.tag_dvd (h : A.Near s t) {f g : ℕ} (hf : f < max (A.hi s) (A.hi t))
    (hg : min (A.lo s) (A.lo t) ≤ g) : P A.K (f+1) ∣ P A.M g :=
  dvd_trans (P_dvd hf) (dvd_trans h.tags (P_dvd hg))

lemma near_compatible {f n : ℕ} {z : ℕ × ℕ} (hz : z.1+z.2=n) :
    A.Compatible f (digit A.K f n) (digit A.K f z.1) (digit A.K f z.2) :=
  ⟨Nat.mod_lt _ (A.hK _), Nat.mod_lt _ (A.hK _),carry A.K f z,carry_le_one A.hK _ _,digit_mod A.hK hz⟩

lemma digs_mem_fiber {f n : ℕ} {z : ℕ × ℕ} (hz : z ∈ A.edges s t n) (hf : A.Common s t f) :
    digs A.M f z ∈ A.fiber f (digit A.K f z.1) (digit A.K f z.2) (digit A.M f n) (carry A.M f z) := by
  obtain ⟨hs,_,_,hl,hr⟩ := (A.mem_edges).mp hz
  exact mem_fiber.mpr ⟨Nat.mod_lt _ (A.hM _),Nat.mod_lt _ (A.hM _),digit_mod A.hM hs,
    hl f hf.1.1 hf.1.2,hr f hf.2.1 hf.2.2⟩

lemma code_active {a f : ℕ} (hf : A.Active s f) :
    (A.keyAt s a).code f = A.code f (digit A.K f a) (digit A.M f a) := if_pos hf

lemma swap_edges {z : ℕ × ℕ} {n : ℕ} : z.swap ∈ A.edges t s n ↔ z ∈ A.edges s t n := by
  simp only [mem_edges, Prod.fst_swap,Prod.snd_swap, Nat.add_comm z.2 z.1]; tauto
lemma swap_good {z : ℕ × ℕ} {n : ℕ} : A.Good t s n z.swap ↔ A.Good s t n z := by
  simp only [Good,Common,Prod.swap_swap]; exact ⟨fun h f hf => (h f hf.symm).symm,
    fun h f hf => (h f hf.symm).symm⟩

/-- Membership of a live endpoint in this stage can be read above the whole active window. -/
def StageStable (A : Layout) (s : ℕ) : Prop := ∀ a b, A.liveAt s a → A.liveAt s b →
  a / P A.M (A.hi s) = b / P A.M (A.hi s) → A.stage a = s → A.stage b = s

/-- The intersection of the two intervals of hidden physical digits. -/
def sigLo (A : Layout) (s t : ℕ) := max (A.lowEd s) (A.lowEd t)
def sigHi (A : Layout) (s t : ℕ) := min (A.highEd s) (A.highEd t)
abbrev Table := ℕ → ℕ → ℕ → Multiset (ℕ × ℕ × ℕ)

/-- Outside the hidden intersection we store no table. Target tag digits on the
intersection can already be read from the bottom field under `Near.tags`. -/
def signature (A : Layout) (s t n : ℕ) : ℕ × ℕ × (ℕ → Table) :=
  (n % P A.M (A.sigLo s t), n / P A.M (A.sigHi s t), fun f =>
    if A.sigLo s t ≤ f ∧ f < A.sigHi s t then A.tab f (digit A.K f n) (digit A.M f n)
    else fun _ _ _ => 0)

end Layout
end Erdos66.Geom
