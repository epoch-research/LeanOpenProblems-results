import Submission.Common

/-! Indexed ordered paths. A path system is closed under restricting to intervals.
The counting estimates use finsets of indexed paths; `List.ofFn` changes back to
Common's representation without identifying any two paths. -/

namespace E571.TidyProof
open Finset

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

abbrev Word (V : Type) (n : ℕ) := Fin (n+1) → V

def atPos (p : Word V n) (i : ℕ) (h : i ≤ n) : V := p ⟨i, by omega⟩

def piece (p : Word V n) (a j : ℕ) (h : a+j ≤ n) : Word V j :=
  fun i ↦ atPos p (a+i.val) (by have := i.isLt; omega)

theorem at_piece (p : Word V n) (a j i) (h : a+j ≤ n) (hi : i ≤ j) :
    atPos (piece p a j h) i hi = atPos p (a+i) (by omega) := rfl

theorem piece_piece (p : Word V n) (a j b t) (h : a+j ≤ n) (ht : b+t ≤ j) :
    piece (piece p a j h) b t ht = piece p (a+b) t (by omega) := by
  funext i
  apply congrArg p
  exact Fin.ext (Nat.add_assoc ..).symm

theorem piece_all (p : Word V n) : piece p 0 n (by omega) = p := by
  funext i
  apply congrArg p
  exact Fin.ext (Nat.zero_add _)

def Chain (G : SimpleGraph V) (p : Word V n) : Prop :=
  ∀ i (h : i < n), G.Adj (atPos p i (by omega)) (atPos p (i+1) h)

theorem Chain.piece {p : Word V n} (hp : Chain G p) (a j) (h : a+j ≤ n) :
    Chain G (piece p a j h) := fun i hi ↦ hp (a+i) (by omega)

theorem inj_piece {p : Word V n} (hp : Function.Injective p) (a j) (h : a+j ≤ n) :
    Function.Injective (piece p a j h) := by
  intro i l he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (hp he)))

theorem list_path {p : Word V n} (hp : Chain G p) (hinj : Function.Injective p) :
    PathOn G n (List.ofFn p) :=
  ⟨List.length_ofFn, List.nodup_ofFn.mpr hinj, List.isChain_ofFn.mpr fun i hi ↦ hp i (by omega)⟩

theorem list_mem_paths [Fintype V] {p : Word V n} (hp : Chain G p) (hinj : Function.Injective p) :
    List.ofFn p ∈ paths G n := by
  classical
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ p), list_path hp hinj⟩

theorem list_ends (p : Word V n) : Ends (List.ofFn p) (atPos p 0 (Nat.zero_le _))
    (atPos p n le_rfl) := by
  simp only [Ends, List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.length_ofFn,
    Nat.add_sub_cancel, List.getElem?_ofFn, Nat.zero_lt_succ, Nat.lt_succ_self, dite_true, atPos, and_self]

theorem list_interior {p : Word V n} {v : V} (h : v ∈ (List.ofFn p).tail.dropLast) :
    ∃ i, ∃ hi : i < n, 0 < i ∧ atPos p i hi.le = v := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have hl : i < n-1 := by simpa using hi
  exact ⟨i+1, by omega, by omega, by simpa [List.getElem_dropLast, List.getElem_tail, atPos] using he⟩

theorem eq_at_of_piece {p q : Word V n} {a j : ℕ} (h : a+j ≤ n)
    (he : piece p a j h = piece q a j h) (i : Fin (n+1)) (hi : a ≤ i.val) (hi' : i.val ≤ a+j) :
    p i = q i := by
  have hh := congrFun he (⟨i.val-a,by omega⟩ : Fin (j+1))
  simpa [piece, atPos, Nat.add_sub_of_le hi] using hh

/-- Two overlapping pieces sharing their cut vertex determine the whole path. -/
theorem eq_of_split {p q : Word V n} {a : ℕ} (ha : a ≤ n)
    (h₁ : piece p 0 a (by omega) = piece q 0 a (by omega))
    (h₂ : piece p a (n-a) (by omega) = piece q a (n-a) (by omega)) : p = q := by
  funext i
  by_cases h : i.val ≤ a
  · have he := congrFun h₁ (⟨i.val, by omega⟩ : Fin (a+1))
    simpa [piece, atPos] using he
  · have he := congrFun h₂ (⟨i.val-a, by have := i.isLt; omega⟩ : Fin (n-a+1))
    simpa [piece, atPos, Nat.add_sub_of_le (by omega : a ≤ i.val)] using he

structure System (G : SimpleGraph V) where
  pool : (n : ℕ) → Finset (Word V n)
  valid : ∀ {n} {p : Word V n}, p ∈ pool n → Chain G p ∧ Function.Injective p
  sub : ∀ {n} {p : Word V n}, p ∈ pool n → ∀ a j (h : a+j ≤ n), piece p a j h ∈ pool j

namespace System

variable (B : System G)

open scoped Classical in
noncomputable def fiber (j : ℕ) (x y : V) : Finset (Word V j) :=
  (B.pool j).filter fun p ↦ atPos p 0 (by omega) = x ∧ atPos p j le_rfl = y

@[simp] theorem mem_fiber {j : ℕ} {p : Word V j} {x y : V} :
    p ∈ B.fiber j x y ↔ p ∈ B.pool j ∧ atPos p 0 (by omega) = x ∧ atPos p j le_rfl = y := by
  classical
  exact mem_filter

def Bounded (t L : ℕ) : Prop := ∀ j, j ≤ t → ∀ x y, (B.fiber j x y).card ≤ L

/-- If the two ends and one cut vertex are fixed, count using the product of the
corresponding two fibers. Works also for a subfamily of eligible paths. -/
theorem cut_bound {a : ℕ} (ha : a ≤ n) (S : Finset (Word V n)) (x z y : V)
    (hS : ∀ p ∈ S, p ∈ B.fiber n x y ∧ atPos p a ha = z) :
    S.card ≤ (B.fiber a x z).card * (B.fiber (n-a) z y).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun p ↦ (piece p 0 a (by omega), piece p a (n-a) (by omega)))
  · intro p hp
    obtain ⟨hf,hz⟩ := hS p hp
    obtain ⟨hm,hx,hy⟩ := (B.mem_fiber).mp hf
    apply mem_product.mpr
    constructor <;> apply (B.mem_fiber).mpr
    · exact ⟨B.sub hm _ _ (by omega), by simpa [at_piece] using hx, by simpa [at_piece] using hz⟩
    · exact ⟨B.sub hm _ _ (by omega), by simpa [at_piece] using hz, by simpa [at_piece, Nat.add_sub_of_le ha] using hy⟩
  · intro p hp q hq he
    exact eq_of_split ha (congrArg Prod.fst he) (congrArg Prod.snd he)

end System

open scoped Classical in
/-- A maximal fiber contains at least an average share, without rounding. -/
theorem max_fiber {α β : Type} (S : Finset α) (T : Finset β) (f : α → β)
    (hne : T.Nonempty) (hm : Set.MapsTo f S T) :
    ∃ b ∈ T, S.card ≤ T.card * (S.filter fun a ↦ f a = b).card := by
  classical
  obtain ⟨b,hb,hmax⟩ := exists_max_image T (fun b ↦ (S.filter fun a ↦ f a = b).card) hne
  refine ⟨b,hb,?_⟩
  calc
    S.card = _ := card_eq_sum_card_fiberwise hm
    _ ≤ _ := T.sum_le_card_nsmul _ _ hmax

end E571.TidyProof
