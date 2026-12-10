/-
Copyright (c) 2026 Jineon Baek. All rights reserved.
Released under Apache 2.0 license.
Authors: Jineon Baek

Trimmed and namespaced from LeanPool.ErdosTuzaValtr.Main.CapCup and its
Lib.List / Config prerequisites. Adapted for this submission and Lean 4.33.1.
-/
import FormalConjecturesUtil

/-!
# The abstract cup–cap theorem

For an arbitrary ternary relation on a linearly ordered type, more than
`choose (a+b) a` points contain an increasing `(a+2)`-cap or `(b+2)`-cup.
Here cap/cup only tests consecutive triples. No geometric conclusion is
asserted in this module. No Etv, mirror, or abstract polygon machinery is used.
-/

noncomputable section

variable {α : Type*}

/-- Decidability for ternary relations. -/
abbrev Erdos107CupCap.DecidableRel3 (r : α → α → α → Prop) := ∀ a b c, Decidable (r a b c)

/-- Local notion for a list whose elements all lie in a finset. -/
protected def List.CupCapIn (l : List α) (S : Finset α) : Prop :=
  ∀ a : α, a ∈ l → a ∈ S

namespace List

variable (R : α → α → α → Prop)

/-- `CupCapChain3 R a b l` means `R` holds for every three consecutive entries of `a :: b :: l`. -/
inductive CupCapChain3 : α → α → List α → Prop
  | nil {a b : α} : CupCapChain3 a b []
  | cons : ∀ {a b c : α} {l : List α}, R a b c → CupCapChain3 b c l → CupCapChain3 a b (c :: l)

/-- `CupCapChain3' R l` means `R` holds for every three consecutive entries of `l`. -/
def CupCapChain3' : List α → Prop
  | nil => True
  | [_] => True
  | a :: b :: l => CupCapChain3 R a b l

variable {R}

@[simp]
theorem cupCapChain3_cons {a b c : α} {l : List α} : CupCapChain3 R a b (c :: l) ↔ R a b c ∧ CupCapChain3 R b c l :=
  ⟨fun p => by cases p with | cons n p => exact ⟨n, p⟩, fun ⟨n, p⟩ => p.cons n⟩

@[simp]
theorem cupCapChain3_nil {a b : α} : CupCapChain3 R a b [] := CupCapChain3.nil

instance decidableCupCapChain3 [Erdos107CupCap.DecidableRel3 R] (a b : α) (l : List α) : Decidable (CupCapChain3 R a b l) := by
  induction l generalizing a b <;> simp only [CupCapChain3.nil, cupCapChain3_cons] <;> infer_instance

instance decidableCupCapChain3' [Erdos107CupCap.DecidableRel3 R] (l : List α) : Decidable (CupCapChain3' R l) := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exact instDecidableTrue
  · exact instDecidableTrue
  · exact decidableCupCapChain3 a b l

end List

section ListIn

theorem List.cupCap_in_superset {l : List α} {S T : Finset α} (h : S ⊆ T) : l.CupCapIn S → l.CupCapIn T :=
  fun l_in_S _ al => h (l_in_S _ al)

theorem List.cupCap_subset_in {l1 l2 : List α} {S : Finset α} (h : l1 ⊆ l2) (h_l2 : l2.CupCapIn S) : l1.CupCapIn S :=
  fun a ha => h_l2 a (h ha)

@[simp]
theorem List.cupCap_nil_in {S : Finset α} : [].CupCapIn S := by simp [List.CupCapIn]

@[simp]
theorem List.cupCap_cons_in {a : α} {l : List α} {S : Finset α} : (a :: l).CupCapIn S ↔ a ∈ S ∧ l.CupCapIn S := by
  simp [List.CupCapIn]

@[simp]
theorem List.cupCap_append_in {l1 l2 : List α} {S : Finset α} : (l1 ++ l2).CupCapIn S ↔ l1.CupCapIn S ∧ l2.CupCapIn S := by
  constructor
  · intro h
    refine ⟨fun a al1 => ?_, fun a al2 => ?_⟩
    · exact h a (List.mem_append_left l2 al1)
    · exact h a (List.mem_append_right l1 al2)
  · rintro ⟨h1, h2⟩ a al12
    rw [List.mem_append] at al12
    rcases al12 with al1 | al2
    · exact h1 a al1
    · exact h2 a al2

end ListIn

def List.cupCap_takeHead : ∀ {l : List α}, l ≠ [] → Σ' (h1 : α) (t : List α), l = h1 :: t
  | [], h => absurd rfl h
  | h1 :: t, _ => ⟨h1, t, rfl⟩


def List.cupCap_takeHead2 : ∀ {l : List α}, 2 ≤ l.length → Σ' (h1 h2 : α) (t : List α), l = h1 :: h2 :: t
  | [], h => absurd h (Bool.of_decide_false rfl)
  | [_], h => absurd h (Bool.of_decide_false rfl)
  | a :: b :: t, _ => ⟨a, b, t, rfl⟩


def List.cupCap_takeLast2 : ∀ {l : List α}, 2 ≤ l.length → Σ' (e1 e2 : α) (m : List α), l = m ++ [e1, e2]
  | [], h => absurd h (Bool.of_decide_false rfl)
  | [_], h => absurd h (Bool.of_decide_false rfl)
  | [a, b], _ => ⟨a, b, [], rfl⟩
  | a :: b :: c :: t, _ =>
    let h : 2 ≤ (b :: c :: t).length := (2 : ℕ).le_add_left (List.length t)
    let ⟨e1, e2, m', eq_l'⟩ := List.cupCap_takeLast2 h
    ⟨e1, e2, a :: m', congr_arg (List.cons a) eq_l'⟩


namespace List

variable {R : α → α → α → Prop}

theorem cupCapChain3_split {a b c d : α} {l1 l2 : List α} :
    CupCapChain3 R a b (l1 ++ c :: d :: l2) ↔ CupCapChain3 R a b (l1 ++ [c, d]) ∧ CupCapChain3 R c d l2 := by
  induction l1 generalizing a b with
  | nil => simp only [nil_append, cupCapChain3_cons, CupCapChain3.nil, and_true, and_assoc]
  | cons x l1 IH => simp only [cons_append, cupCapChain3_cons, IH, and_assoc]

@[simp]
theorem cupCapChain3_append_cons3 {a b c d e : α} {l1 l2 : List α} :
    CupCapChain3 R a b (l1 ++ c :: d :: e :: l2) ↔
      CupCapChain3 R a b (l1 ++ [c, d]) ∧ R c d e ∧ CupCapChain3 R d e l2 :=
  by rw [cupCapChain3_split, cupCapChain3_cons]

@[simp]
theorem cupCapChain3'_nil : CupCapChain3' R [] :=
  trivial

@[simp]
theorem cupCapChain3'_singleton (a : α) : CupCapChain3' R [a] :=
  trivial

@[simp]
theorem cupCapChain3'_pair (a b : α) : CupCapChain3' R [a, b] :=
  CupCapChain3.nil

@[simp]
theorem cupCapChain3'_cons {x y z l} : CupCapChain3' R (x :: y :: z :: l) ↔ R x y z ∧ CupCapChain3' R (y :: z :: l) :=
  cupCapChain3_cons

theorem cupCapChain3'_split {a b : α} :
    ∀ {l1 l2 : List α},
      CupCapChain3' R (l1 ++ a :: b :: l2) ↔ CupCapChain3' R (l1 ++ [a, b]) ∧ CupCapChain3' R (a :: b :: l2)
  | [], l2 => (and_iff_right (cupCapChain3'_pair a b)).symm
  | [c], l2 => by simp
  | c :: d :: l1, l2 => cupCapChain3_split

@[simp]
theorem cupCapChain3'_append_cons3 {a b c : α} {l1 l2 : List α} :
    CupCapChain3' R (l1 ++ a :: b :: c :: l2) ↔
      CupCapChain3' R (l1 ++ [a, b]) ∧ R a b c ∧ CupCapChain3' R (b :: c :: l2) :=
  by rw [cupCapChain3'_split, cupCapChain3'_cons]

/-- Extract a consecutive triple using natural-number indices. -/
theorem CupCapChain3'.rel_getElem {l : List α} (h : CupCapChain3' R l)
    (i : ℕ) (hi : i + 2 < l.length) : R l[i] l[i + 1] l[i + 2] := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      cases l with
      | nil => simp at hi
      | cons b l =>
        cases l with
        | nil => simp at hi
        | cons c l => exact (cupCapChain3'_cons.mp h).1
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      have ht : CupCapChain3' R l := by
        cases l with
        | nil => trivial
        | cons b l =>
          cases l with
          | nil => trivial
          | cons c l => exact (cupCapChain3'_cons.mp h).2
      simpa only [List.getElem_cons_succ] using ih ht (by simp only [List.length_cons] at hi; omega)

/-- Extract a consecutive triple using finite indices. -/
theorem CupCapChain3'.rel_get {l : List α} (h : CupCapChain3' R l)
    (i j k : Fin l.length) (hij : j.val = i.val + 1) (hjk : k.val = j.val + 1) :
    R (l.get i) (l.get j) (l.get k) := by
  have hh := h.rel_getElem i.val (by omega)
  simpa only [List.get_eq_getElem, hij, hjk, Nat.add_assoc] using hh

end List

namespace Erdos107CupCap

/-- A configuration: a decidable ternary "cup" relation on a linearly ordered type. -/
structure Config (α : Type _) [LinearOrder α] where
  /-- The ternary cup relation of the configuration. -/
  Cup3 : α → α → α → Prop
  /-- The cup relation is decidable. -/
  DecidableCup3 : DecidableRel3 Cup3
namespace Config

variable {α : Type _} [ord : LinearOrder α] (C : Config α)

attribute [instance] Config.DecidableCup3

/-- The 3-cap relation is the negation of the 3-cup relation. -/
def Cap3 (a b c : α) : Prop :=
  ¬C.Cup3 a b c

/-- The 3-cap relation is decidable. -/
@[reducible]
def DecidableCap3 : DecidableRel3 C.Cap3 := fun a b c => @instDecidableNot _ (C.DecidableCup3 a b c)

attribute [instance] DecidableCap3

/-- A cap is a strictly increasing list whose consecutive triples are 3-caps. -/
def Cap (l : List α) : Prop :=
  l.IsChain (· < ·) ∧ l.CupCapChain3' C.Cap3

/-- A cup is a strictly increasing list whose consecutive triples are 3-cups. -/
def Cup (l : List α) : Prop :=
  l.IsChain (· < ·) ∧ l.CupCapChain3' C.Cup3

/-- An `n`-cap is a cap of length `n`. -/
def NCap (n : ℕ) (l : List α) : Prop :=
  C.Cap l ∧ l.length = n

/-- An `n`-cup is a cup of length `n`. -/
def NCup (n : ℕ) (l : List α) : Prop :=
  C.Cup l ∧ l.length = n

/-- A finset has an `n`-cap if some `n`-cap lies inside it. -/
def HasNCap (n : ℕ) (S : Finset α) : Prop :=
  ∃ l : List α, C.NCap n l ∧ l.CupCapIn S

/-- A finset has an `n`-cup if some `n`-cup lies inside it. -/
def HasNCup (n : ℕ) (S : Finset α) : Prop :=
  ∃ l : List α, C.NCup n l ∧ l.CupCapIn S

end Config

variable {α : Type _} [LinearOrder α] {C : Config α}

namespace Config

namespace Cap

@[simp]
protected theorem nil : C.Cap [] := by rw [Config.Cap]; tauto

@[simp]
protected theorem singleton (a : α) : C.Cap [a] := by rw [Config.Cap]; simp

@[simp]
protected theorem pair {a b : α} : C.Cap [a, b] ↔ a < b := by rw [Config.Cap]; simp

@[simp]
protected theorem cons3 {a b c : α} {l : List α} :
    C.Cap (a::b::c::l) ↔ a < b ∧ C.Cap3 a b c ∧ C.Cap (b::c::l) := by
  simp only [Config.Cap, List.isChain_cons_cons, List.cupCapChain3'_cons]
  tauto

@[simp]
protected theorem append_cons3 {a b c : α} {l1 l2 : List α} :
    C.Cap (l1 ++ a::b::c::l2) ↔ C.Cap (l1 ++ [a, b]) ∧ C.Cap3 a b c ∧ C.Cap (b::c::l2) := by
  simp only [Config.Cap, List.cupCapChain3'_append_cons3, List.isChain_append_cons_cons,
    List.isChain_cons_cons]
  tauto

end Cap

namespace Cup

@[simp]
protected theorem nil : C.Cup [] := by rw [Config.Cup]; tauto

@[simp]
protected theorem singleton (a : α) : C.Cup [a] := by rw [Config.Cup]; simp

@[simp]
protected theorem pair {a b : α} : C.Cup [a, b] ↔ a < b := by rw [Config.Cup]; simp

@[simp]
protected theorem cons3 {a b c : α} {l : List α} :
    C.Cup (a::b::c::l) ↔ a < b ∧ C.Cup3 a b c ∧ C.Cup (b::c::l) := by
  simp only [Config.Cup, List.isChain_cons_cons, List.cupCapChain3'_cons]
  tauto

@[simp]
protected theorem append_cons3 {a b c : α} {l1 l2 : List α} :
    C.Cup (l1 ++ a::b::c::l2) ↔ C.Cup (l1 ++ [a, b]) ∧ C.Cup3 a b c ∧ C.Cup (b::c::l2) := by
  simp only [Config.Cup, List.cupCapChain3'_append_cons3, List.isChain_append_cons_cons,
    List.isChain_cons_cons]
  tauto

end Cup

end Config

theorem hasNCap_supset {n : ℕ} {S1 S2 : Finset α} (h : S1 ⊆ S2) (h1 : C.HasNCap n S1) :
    C.HasNCap n S2 := by
  obtain ⟨c1, h1⟩ := h1
  exact ⟨c1, h1.left, fun a a_c1 => h (h1.right a a_c1)⟩

theorem hasNCup_supset {n : ℕ} {S1 S2 : Finset α} (h : S1 ⊆ S2) (h1 : C.HasNCup n S1) :
    C.HasNCup n S2 := by
  obtain ⟨c1, h1⟩ := h1
  exact ⟨c1, h1.left, fun a a_c1 => h (h1.right a a_c1)⟩

namespace Config

variable {α : Type _} [LinearOrder α] (C : Config α)

theorem has_cap2_cup2 {S : Finset α} (hS : 1 < S.card) : C.HasNCap 2 S ∧ C.HasNCup 2 S := by
  set l := S.sort (· ≤ ·) with eq_l
  have hl : 2 ≤ l.length := by rw [eq_l, Finset.length_sort]; exact hS
  rcases List.cupCap_takeHead2 hl with ⟨a, b, t, eq_ab⟩
  have sorted : l.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  rw [eq_ab] at sorted
  have a_lt_b : a < b := (List.pairwise_cons.mp sorted).1 b (by simp)
  have a_in_S : a ∈ S := by
    have : a ∈ l := by rw [eq_ab]; simp
    rwa [eq_l, Finset.mem_sort] at this
  have b_in_S : b ∈ S := by
    have : b ∈ l := by rw [eq_ab]; simp
    rwa [eq_l, Finset.mem_sort] at this
  refine ⟨⟨[a, b], ⟨?_, rfl⟩, ?_⟩, ⟨[a, b], ⟨?_, rfl⟩, ?_⟩⟩
  · rw [Cap.pair]; exact a_lt_b
  · rw [List.cupCap_cons_in, List.cupCap_cons_in]; exact ⟨a_in_S, b_in_S, List.cupCap_nil_in⟩
  · rw [Cup.pair]; exact a_lt_b
  · rw [List.cupCap_cons_in, List.cupCap_cons_in]; exact ⟨a_in_S, b_in_S, List.cupCap_nil_in⟩

theorem binom_eq (a b : ℕ) :
    (a + b + 2).choose (a + 1) = (a + b + 1).choose a + (a + b + 1).choose (a + 1) :=
  rfl

theorem cap_cup (a b : ℕ) (S : Finset α) (hS : Nat.choose (a + b) a < S.card) :
    C.HasNCap (a + 2) S ∨ C.HasNCup (b + 2) S := by
  classical
  revert a b S hS
  refine Nat.pincerRecursion ?_ ?_ ?_
  -- case b = 0
  · intro a S hS
    rw [Nat.add_zero, Nat.choose_self] at hS
    right
    exact (C.has_cap2_cup2 hS).right
  -- case a = 0
  · intro a S hS
    rw [Nat.zero_add, Nat.choose_zero_right] at hS
    left
    exact (C.has_cap2_cup2 hS).left
  -- diagonal induction
  · intro a b
    set sz_ab1 := (a + (b + 1)).choose a with eq_sz_ab1
    set sz_a1b := (a + 1 + b).choose (a + 1) with eq_sz_a1b
    set sz_a1b1 := (a + 1 + (b + 1)).choose (a + 1) with eq_sz_a1b1
    have eq_sz : sz_a1b1 = sz_ab1 + sz_a1b := by
      rw [eq_sz_ab1, eq_sz_a1b, eq_sz_a1b1]
      rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by ring,
        show a + 1 + b = a + (b + 1) by ring, Nat.choose_succ_succ (a + (b + 1)) a]
    -- numerical details now not relevant
    clear eq_sz_ab1 eq_sz_a1b eq_sz_a1b1
    intro hab1 ha1b S hS
    set is_start_of_cap : α → Prop := fun p =>
      ∃ c, C.Cap c ∧ c.CupCapIn S ∧ c.length = a + 2 ∧ p ∈ c.head? with def_is_start_of_cap
    set T := Finset.filter is_start_of_cap S with def_T
    have eq_card : (S \ T).card + T.card = S.card :=
      by
      apply Finset.card_sdiff_add_card_eq_card
      rw [def_T]; exact S.filter_subset is_start_of_cap
    have sz_cases : sz_ab1 < (S \ T).card ∨ sz_a1b < T.card := by by_contra! h; omega
    rcases sz_cases with sz_cases | sz_cases
    -- case sz_ab1 < (S \ T).card
    · rcases hab1 (S \ T) sz_cases with hcap | hcup
      · rcases hcap with ⟨c, ⟨c_cap, c_length⟩, c_in⟩
        have c_nnil : c ≠ [] := by
          rintro rfl
          simp_all
        rcases List.cupCap_takeHead c_nnil with ⟨ch, ct, eq_c⟩
        have h : ch ∈ S \ T := c_in ch (by rw [eq_c]; simp)
        rw [def_T, Finset.mem_sdiff, Finset.mem_filter] at h
        obtain ⟨c_in_S, h⟩ := h
        exfalso
        apply h
        refine ⟨c_in_S, c, c_cap, ?_, ?_, ?_⟩
        · intro x hx
          exact Finset.sdiff_subset (c_in x hx)
        · rw [c_length]
        · rw [eq_c]; simp
      · right
        refine hasNCup_supset ?_ hcup
        exact Finset.sdiff_subset
    -- case sz_a1b < T.card
    · rcases ha1b T sz_cases with hcap | hcup
      · left
        refine hasNCap_supset ?_ hcap
        simp_all
      · rcases hcup with ⟨cl, ⟨cl_cup, cl_length⟩, cl_in_T⟩
        have cl_sz2 : 2 ≤ cl.length := by rw [cl_length]; omega
        rcases List.cupCap_takeLast2 cl_sz2 with ⟨p, q, cl', eq_cl⟩
        clear cl_sz2
        have q_in_T : q ∈ T := cl_in_T q (by rw [eq_cl]; simp)
        rw [def_T, Finset.mem_filter] at q_in_T
        obtain ⟨q_in_S, q_st⟩ := q_in_T
        rcases q_st with ⟨cr, cr_cap, cr_in_S, cr_length, cr_head⟩
        have cr_sz2 : 2 ≤ cr.length := by rw [cr_length]; omega
        rcases List.cupCap_takeHead2 cr_sz2 with ⟨q', r, cr', eq_cr⟩
        clear cr_sz2
        rw [eq_cr, List.head?_cons, Option.mem_some_iff] at cr_head
        subst q'
        by_cases hpqr : C.Cup3 p q r
        · right
          refine ⟨cl ++ [r], ⟨?_, ?_⟩, ?_⟩
          · rw [eq_cl, List.append_assoc]
            rw [show [p, q] ++ [r] = [p, q, r] from rfl, Cup.append_cons3]
            rw [eq_cr] at cr_cap
            refine ⟨?_, ?_, ?_⟩
            · rw [← eq_cl]; exact cl_cup
            · exact hpqr
            · rw [Cup.pair]; exact cr_cap.left.rel
          · rw [List.length_append, List.length_singleton, cl_length]
          · rw [List.cupCap_append_in, List.cupCap_cons_in]
            refine ⟨?_, ?_, List.cupCap_nil_in⟩
            · exact List.cupCap_in_superset (by rw [def_T]; exact Finset.filter_subset _ _) cl_in_T
            · simp_all
        · left
          refine ⟨p::cr, ⟨?_, ?_⟩, ?_⟩
          · rw [eq_cr]
            rw [show p :: q :: r :: cr' = [] ++ p :: q :: r :: cr' from rfl, Cap.append_cons3]
            refine ⟨?_, hpqr, ?_⟩
            · rw [List.nil_append, Cap.pair]
              rw [eq_cl] at cl_cup
              have h_infix : [p, q] <:+: cl' ++ [p, q] := ⟨cl', [], by simp⟩
              exact List.isChain_pair.mp (cl_cup.left.infix h_infix)
            · simp_all
          · rw [List.length_cons, cr_length]
          · simp_all

end Config

end Erdos107CupCap

end
