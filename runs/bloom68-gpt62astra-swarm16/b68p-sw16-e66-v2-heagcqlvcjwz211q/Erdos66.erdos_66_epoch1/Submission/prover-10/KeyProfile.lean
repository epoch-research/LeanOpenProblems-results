import FormalConjecturesUtil

/-! # Counting labeled antidiagonal pairs from mixed-radix digit profiles

For digit slots constrained on both sides, only the multiset of low key pairs
and their outgoing carry matters for each of the two possible incoming carries.
-/

namespace Erdos66.KeyProfile

open Finset
open scoped Classical

noncomputable section

/-- Left and right digit masks, with a possibly lossy digit key on each side. -/
structure Slot where
  radix : ℕ
  radix_pos : 0 < radix
  left : Finset ℕ
  right : Finset ℕ
  left_lt : ∀ a ∈ left, a < radix
  right_lt : ∀ a ∈ right, a < radix
  labelL : ℕ → ℕ
  labelR : ℕ → ℕ

/-- Given target `d` in a slot and incoming carry `c`, admissible digit pairs. -/
def Slot.low (s : Slot) (d c : ℕ) : Finset (ℕ × ℕ) :=
  (s.left ×ˢ s.right).filter fun q ↦ (q.1 + q.2 + c) % s.radix = d

@[simp] lemma Slot.mem_low (s : Slot) {q : ℕ×ℕ} {d c : ℕ} : q ∈ s.low d c ↔
    q.1 ∈ s.left ∧ q.2 ∈ s.right ∧ (q.1 + q.2 + c) % s.radix = d := by
  simp [low, and_assoc]

/-- `rows` keeps exactly the information visible to the rest of the digits and selectors. -/
def Slot.rows (s : Slot) (d c : ℕ) : Multiset (ℕ × ℕ × ℕ) :=
  (s.low d c).val.map fun q ↦ (s.labelL q.1, s.labelR q.2, (q.1 + q.2 + c) / s.radix)

def Slot.profile (s : Slot) (d : ℕ) := (s.rows d 0, s.rows d 1)

def Slot.profSet (s : Slot) := (range s.radix).image s.profile

lemma Slot.carry_le (s : Slot) {a b c : ℕ} (ha : a∈s.left) (hb : b∈s.right) (hc : c≤1) :
    (a+b+c)/s.radix ≤ 1 := by
  have ha' := s.left_lt a ha
  have hb' := s.right_lt b hb
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul s.radix_pos).2 (by omega))

lemma Slot.carry_of_mem_rows (s : Slot) {d c : ℕ} (hc : c≤1) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ s.rows d c) : p.2.2 ≤ 1 := by
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨h1,h2,-⟩ := s.mem_low.mp hq
  exact s.carry_le h1 h2 hc

lemma Slot.rows_eq_of_profile_eq (s : Slot) {d d' c : ℕ} (h : s.profile d = s.profile d') (hc : c≤1) :
    s.rows d c = s.rows d' c := by
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Decompose all digits, dropping no information from the high quotient. Masks and
keys are kept separate so that weights may be arbitrary functions of the keys. -/
def validL : List Slot → ℕ → Prop
  | [], _ => True
  | s::ss, a => a%s.radix ∈ s.left ∧ validL ss (a/s.radix)

def validR : List Slot → ℕ → Prop
  | [], _ => True
  | s::ss, a => a%s.radix ∈ s.right ∧ validR ss (a/s.radix)

def keyL : List Slot → ℕ → List ℕ × ℕ
  | [], a => ([], a)
  | s::ss, a => ((s.labelL (a%s.radix))::(keyL ss (a/s.radix)).1, (keyL ss (a/s.radix)).2)

def keyR : List Slot → ℕ → List ℕ × ℕ
  | [], a => ([], a)
  | s::ss, a => ((s.labelR (a%s.radix))::(keyR ss (a/s.radix)).1, (keyR ss (a/s.radix)).2)

def validPairs (ss : List Slot) (n c : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact (range (n+1) ×ˢ range (n+1)).filter fun q ↦
    q.1+q.2+c=n ∧ validL ss q.1 ∧ validR ss q.2

@[simp] lemma mem_validPairs {ss n c} {q : ℕ × ℕ} : q ∈ validPairs ss n c ↔
    q.1+q.2+c=n ∧ validL ss q.1 ∧ validR ss q.2 := by
  classical
  simp only [validPairs, mem_filter, mem_product, mem_range]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨by have := h.1; omega, by have := h.1; omega⟩, h⟩

abbrev Key := List ℕ × ℕ

def keySum {W : Type*} [AddCommMonoid W] (ss : List Slot) (n c : ℕ) (F : Key → Key → W) : W :=
  ∑ q ∈ validPairs ss n c, F (keyL ss q.1) (keyR ss q.2)

private def joinQ (s : Slot) (u h : ℕ×ℕ) : ℕ×ℕ :=
  (u.1 + s.radix*h.1, u.2 + s.radix*h.2)

private lemma join_cells {ss n c} {s : Slot} {u h : ℕ×ℕ} (hu : u ∈ s.low (n%s.radix) c)
    (hh : h ∈ validPairs ss (n/s.radix) ((u.1+u.2+c)/s.radix)) :
    joinQ s u h ∈ validPairs (s::ss) n c := by
  obtain ⟨hal,hbr,hmod⟩ := s.mem_low.mp hu
  obtain ⟨hdiv,hL,hR⟩ := mem_validPairs.mp hh
  have hal' := s.left_lt _ hal
  have hbr' := s.right_lt _ hbr
  apply mem_validPairs.mpr
  constructor
  · calc
      _ = (u.1+u.2+c)+s.radix*(h.1+h.2) := by dsimp [joinQ]; ring
      _ = ((u.1+u.2+c)%s.radix) + s.radix*(h.1+h.2+(u.1+u.2+c)/s.radix) := by
        have e := Nat.mod_add_div (u.1+u.2+c) s.radix
        rw [Nat.mul_add s.radix (h.1+h.2)]; omega
      _ = n := by rw [hdiv,hmod,Nat.mod_add_div]
  · simp [joinQ, validL, validR, Nat.mod_eq_of_lt hal', Nat.mod_eq_of_lt hbr',
      Nat.div_eq_of_lt hal', Nat.div_eq_of_lt hbr', Nat.add_mul_div_left _ _ s.radix_pos, hal,hbr,hL,hR]

private lemma split_cells {ss n c} {s : Slot} {p : ℕ×ℕ} (hp : p ∈ validPairs (s::ss) n c) :
    (p.1%s.radix,p.2%s.radix) ∈ s.low (n%s.radix) c ∧
      (p.1/s.radix,p.2/s.radix) ∈ validPairs ss (n/s.radix) ((p.1%s.radix+p.2%s.radix+c)/s.radix) := by
  obtain ⟨hn,h1,h2⟩ := mem_validPairs.mp hp
  obtain ⟨hl,hL⟩ := h1
  obtain ⟨hr,hR⟩ := h2
  have e : p.1%s.radix + p.2%s.radix + c + s.radix*(p.1/s.radix + p.2/s.radix) = n := by
    have e1 := Nat.mod_add_div p.1 s.radix
    have e2 := Nat.mod_add_div p.2 s.radix
    rw [Nat.mul_add]; omega
  refine ⟨s.mem_low.mpr ⟨hl,hr,?_⟩, mem_validPairs.mpr ⟨?_,hL,hR⟩⟩
  · rw [←e, Nat.add_mul_mod_self_left]
  · rw [←e, Nat.add_mul_div_left _ _ s.radix_pos]; omega

/-- One positional slice as a linear functional of the local row table. -/
theorem keySum_cons {W : Type*} [AddCommMonoid W] (s : Slot) (ss : List Slot)
    (n c : ℕ) (F : Key → Key → W) :
    keySum (s::ss) n c F = ((s.rows (n%s.radix) c).map fun z ↦
      keySum ss (n/s.radix) z.2.2 fun k l ↦ F (z.1::k.1,k.2) (z.2.1::l.1,l.2)).sum := by
  classical
  rw [Slot.rows, Multiset.map_map]
  change _ = ∑ a ∈ s.low (n%s.radix) c, ∑ b ∈ validPairs ss (n/s.radix) ((a.1+a.2+c)/s.radix), _
  rw [Finset.sum_sigma']
  unfold keySum
  refine Finset.sum_bij' (fun p _ ↦ ⟨(p.1%s.radix,p.2%s.radix),(p.1/s.radix,p.2/s.radix)⟩)
          (fun p _ ↦ joinQ s p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_sigma.mpr (split_cells ha)
  · intro a ha; exact join_cells (Finset.mem_sigma.mp ha).1 (Finset.mem_sigma.mp ha).2
  · intro a _; ext <;> simp [joinQ,Nat.mod_add_div]
  · intro a ha
    obtain ⟨hal,hbr,-⟩ := s.mem_low.mp (Finset.mem_sigma.mp ha).1
    rcases a with ⟨⟨a,b⟩,⟨k,l⟩⟩
    have ha' := s.left_lt _ hal
    have hb' := s.right_lt _ hbr
    simp [joinQ, Nat.add_mul_div_left _ _ s.radix_pos, Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb',
      Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb']
  · intro _ _; rfl

/-- Full low profile, with uncompressed high quotient. -/
def Profile : List Slot → Type
  | [] => ℕ
  | _::ss => (Multiset (ℕ×ℕ×ℕ) × Multiset (ℕ×ℕ×ℕ)) × Profile ss

def describe : (ss : List Slot) → ℕ → Profile ss
  | [], n => n
  | s::ss, n => (s.profile (n%s.radix),describe ss (n/s.radix))

/-- Equal descriptors give identical weighted key-edge sums, for *arbitrary* functions
of both keys, positive or otherwise. This includes incidences and edge multiplicity. -/
theorem keySum_congr {W : Type*} [AddCommMonoid W] (ss : List Slot) {n m c : ℕ}
    (eq : describe ss n = describe ss m) (hc : c≤1) (F : Key → Key → W) :
    keySum ss n c F = keySum ss m c F := by
  induction ss generalizing n m c F with
  | nil => change n=m at eq; rw [eq]
  | cons s ss ih =>
    have he := congrArg Prod.fst eq
    have ht := congrArg Prod.snd eq
    have e := s.rows_eq_of_profile_eq he hc
    rw [keySum_cons, keySum_cons, e]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro z hz
    exact ih ht (s.carry_of_mem_rows hc hz) _

lemma keySum_eq_antidiagonal {W : Type*} [AddCommMonoid W] (ss : List Slot) (n : ℕ) (F : Key → Key → W) :
    keySum ss n 0 F = ∑ q ∈ (antidiagonal n).filter (fun q ↦ validL ss q.1 ∧ validR ss q.2),
      F (keyL ss q.1) (keyR ss q.2) := by
  have h : validPairs ss n 0 = (antidiagonal n).filter (fun q ↦ validL ss q.1 ∧ validR ss q.2) := by
    ext p
    simp only [mem_validPairs, add_zero, mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
  rw [keySum, h]

/-- Multisets with at most `n` letters from a prescribed alphabet. -/
def sacks {α} [DecidableEq α] (letters : Finset α) : ℕ → Finset (Multiset α)
  | 0 => {0}
  | n+1 => insert 0 ((letters ×ˢ sacks letters n).image fun p ↦ p.1 ::ₘ p.2)

lemma zero_mem_sacks {α} [DecidableEq α] (letters : Finset α) (n : ℕ) : 0 ∈ sacks letters n := by
  cases n <;> simp [sacks]

lemma mem_sacks {α} [DecidableEq α] (letters : Finset α) {n : ℕ} (l : Multiset α)
    (hl : l.card ≤ n) (ha : ∀ x ∈ l, x∈letters) : l ∈ sacks letters n := by
  induction n generalizing l with
  | zero =>
    have : l=0 := Multiset.card_eq_zero.mp (by omega)
    simp [this, sacks]
  | succ n ih =>
    induction l using Multiset.induction_on with
    | empty => exact zero_mem_sacks ..
    | cons a l _ =>
      rw [sacks]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image_of_mem (a := (a,l))
      apply Finset.mem_product.mpr
      refine ⟨ha a (by simp), ih _ ?_ (fun x hx ↦ ha x (by simp [hx]))⟩
      simpa using hl

lemma card_sacks_le {α} [DecidableEq α] (letters : Finset α) (n : ℕ) :
    (sacks letters n).card ≤ (letters.card+1)^n := by
  induction n with
  | zero => simp [sacks]
  | succ n ih =>
    rw [sacks]
    apply (Finset.card_insert_le _ _).trans
    have h := Finset.card_image_le (s := letters ×ˢ sacks letters n) (f := fun p ↦ p.1 ::ₘ p.2)
    rw [Finset.card_product] at h
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left letters.card ih, show 0<(letters.card+1)^n from pow_pos (by omega) _]

lemma Slot.profSet_card_le (s : Slot) : s.profSet.card ≤ s.radix := by
  exact Finset.card_image_le.trans_eq (by simp)

/-- Sparse row-table coding. `M` may be taken as a uniform cyclic pair count of the slot,
including guard and local tag multiplicities. No dependence on the original ambient radix
remains except via the number of labels visible to the outer selector. -/
lemma Slot.profSet_card_sparse (s : Slot) (M : ℕ)
    (hs : ∀ d < s.radix, ∀ c ≤ 1, (s.low d c).card ≤ M) :
    s.profSet.card ≤ (2 * (s.left.image s.labelL).card * (s.right.image s.labelR).card + 1) ^ (2*M) := by
  classical
  let al := s.left.image s.labelL
  let ar := s.right.image s.labelR
  let A := al ×ˢ (ar ×ˢ range 2)
  let B := sacks A M
  have hr d c (hd : d < s.radix) (hc : c ≤ 1) : s.rows d c ∈ B := by
    apply mem_sacks
    · simpa [Slot.rows] using hs d hd c hc
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨hl,hr,hv⟩ := s.mem_low.mp ha
      refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hl,Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hr, Finset.mem_range.mpr ?_⟩⟩
      exact Nat.lt_succ_of_le (s.carry_le hl hr hc)
  have hsub : s.profSet ⊆ B ×ˢ B := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨hr v 0 (mem_range.mp hv) (by decide),hr v 1 (mem_range.mp hv) (by decide)⟩
  calc
    _ ≤ (B ×ˢ B).card := Finset.card_le_card hsub
    _ = B.card ^ 2 := by simp [pow_two]
    _ ≤ ((A.card + 1)^M)^2 := by gcongr; exact card_sacks_le ..
    _ = _ := by simp only [A, al, ar, Finset.card_product, Finset.card_range, ← pow_mul]; ring_nf

def RadixProd (ss : List Slot) : ℕ := (ss.map Slot.radix).prod

/-- Reachable profiles fit into this finite codebook, including the unrestricted high quotient. -/
def space : (ss : List Slot) → ℕ → Finset (Profile ss)
  | [], H => range H
  | s::ss, H => s.profSet ×ˢ space ss H

lemma describe_mem (ss : List Slot) (H n : ℕ) (hn : n < RadixProd ss * H) : describe ss n ∈ space ss H := by
  induction ss generalizing n with
  | nil => change n ∈ range H; exact mem_range.mpr (by simpa [RadixProd] using hn)
  | cons s ss ih =>
    apply mem_product.mpr
    refine ⟨Finset.mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt _ s.radix_pos)),ih _ ?_⟩
    have hs : n < (RadixProd ss * H)*s.radix := by simpa [RadixProd,mul_comm,mul_left_comm,mul_assoc] using hn
    exact (Nat.div_lt_iff_lt_mul s.radix_pos).2 hs

theorem card_space (ss : List Slot) (H : ℕ) : (space ss H).card = H * (ss.map (fun s ↦ s.profSet.card)).prod := by
  induction ss with
  | nil => change (range H).card = H * 1; simp
  | cons s ss ih =>
    change (s.profSet ×ˢ space ss H).card = H * (s.profSet.card * _)
    rw [card_product, ih]; ac_rfl

/-- Entropy bound: the number of different key-multiplicity tests required on a whole
interval is bounded by the size of the low codebook times the number of high blocks. -/
lemma card_profiles (ss : List Slot) (H : ℕ) :
    ((range (RadixProd ss*H)).image (describe ss)).card ≤ H * (ss.map (fun s ↦ s.profSet.card)).prod := by
  classical
  rw [← card_space]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
  exact describe_mem _ _ _ (mem_range.mp hn)

end
end Erdos66.KeyProfile
