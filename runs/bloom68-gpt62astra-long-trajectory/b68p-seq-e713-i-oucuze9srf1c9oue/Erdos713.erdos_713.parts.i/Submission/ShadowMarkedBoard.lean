import Submission.ShadowMarkedShape
import Submission.ShadowMarkedWindows
import Submission.LinearRemoval

/-! A board at one pole. Its colors, center choices, spoke assignments, and
switched paths refer to actual host vertices. -/
namespace Shadow713.Marked
open Finset SimpleGraph Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V} {R : Finset (V × V)}

structure Board (G : SimpleGraph V) (R : Finset (V × V)) (X : Type*) where
  o : V
  e : X ↪ V
  g : X → V
  h : V → X → V
  S : V → Finset X
  col : V → Fin 5
  shade : ∀ x, col o = 0 ∧ col (g x) = 1 ∧ col (e x) = 2
  ray : ∀ x, G.Adj (e x) (g x) ∧ G.Adj o (g x)
  rod : ∀ z x, x ∈ S z → G.Adj (e x) (h z x) ∧ G.Adj z (h z x) ∧ (e x,z) ∈ R ∧ col (h z x) = 3 ∧ col z = 4

namespace Board
variable (A : Board G R X)

def pass (T : ℕ) (z : V) (x y : X) := A.g x ≠ A.g y ∧ A.h z x ≠ A.h z y ∧ P3 G (A.h z x) (A.e y) ≤ T

def bad (T : ℕ) (z : V) := (A.S z ×ˢ A.S z).filter fun xy ↦ ¬A.pass T z xy.1 xy.2

def Eligible (T : ℕ) (z : V) (u : Finset X) := u ⊆ A.S z ∧ ∀ x ∈ u, ∀ y ∈ u, x ≠ y → A.pass T z x y

def pool (T : ℕ) (u : Finset X) := univ.filter fun z ↦ A.Eligible T z u

omit [Fintype X] in
@[simp] theorem mem_pool {T : ℕ} {u : Finset X} {z : V} : z ∈ A.pool T u ↔ A.Eligible T z u := by simp [pool]

def limit (T : ℕ) := 1 + 64*(1+3*T)

def blue (T : ℕ) : Finset (Finset X) := univ.filter fun u ↦ u.card = 3 ∧ (A.pool T u).Nonempty ∧ (A.pool T u).card < limit T
@[simp] theorem mem_blue {T : ℕ} {u : Finset X} : u ∈ A.blue T ↔ u.card = 3 ∧ (A.pool T u).Nonempty ∧ (A.pool T u).card < limit T := by simp [blue]

def packet (t : Fin 3 → X) (z : V) : Packet → V := Option.elim' z (fun i ↦ A.h z (t i))

def head (x : Fin 7 → X) : Header → V := Sum.elim (fun ib ↦ if ib.2 then A.g (x ib.1) else A.e (x ib.1)) (fun _ ↦ A.o)

omit [Fintype V] in
private theorem diff_col {c : V → Fin 5} {a b : V} {i j : Fin 5} (ha : c a = i) (hb : c b = j) (h : i ≠ j) : a ≠ b :=
  fun e ↦ h (ha.symm.trans ((congrArg c e).trans hb))

omit [Fintype X] in
theorem head_inj {x : Fin 7 → X} (hx : Injective x) (hg : Injective (A.g ∘ x)) : Injective (A.head x) := by
  apply Injective.sumElim
  · rintro ⟨i,(_|_)⟩ ⟨j,(_|_)⟩ he
    · exact Prod.ext ((A.e.injective.comp hx) he) rfl
    · exact (diff_col (A.shade _).2.2 (A.shade _).2.1 (by decide) he).elim
    · exact (diff_col (A.shade _).2.1 (A.shade _).2.2 (by decide) he).elim
    · exact Prod.ext (hg he) rfl
  · exact fun _ _ _ ↦ Subsingleton.elim ..
  · rintro ⟨i,(_|_)⟩ _
    · exact diff_col (A.shade _).2.2 (A.shade (x i)).1 (by decide)
    · exact diff_col (A.shade _).2.1 (A.shade (x i)).1 (by decide)

omit [Fintype X] in
theorem in_triple (t : Fin 3 → X) (i : Fin 3) : t i ∈ tripleSet t := mem_image_of_mem _ (mem_univ _)

theorem entry_mem {t : Fin 3 → X} {T : ℕ} {z : V} (hz : z ∈ A.pool T (tripleSet t)) (i : Fin 3) : t i ∈ A.S z :=
  ((A.mem_pool).mp hz).1 (in_triple t i)

theorem passes {t : Fin 3 → X} {T : ℕ} {z : V} (ht : Injective t) (hz : z ∈ A.pool T (tripleSet t))
    {i j : Fin 3} (he : i ≠ j) : A.pass T z (t i) (t j) :=
  (A.mem_pool.mp hz).2 _ (in_triple ..) _ (in_triple ..) (ht.ne he)

theorem packet_inj {t : Fin 3 → X} {T : ℕ} {z : V} (ht : Injective t) (hz : z ∈ A.pool T (tripleSet t)) : Injective (A.packet t z) := by
  rintro (i|i) (j|j) h
  · rfl
  · exact ((A.rod _ _ (A.entry_mem hz j)).2.1.ne h).elim
  · exact ((A.rod _ _ (A.entry_mem hz i)).2.1.ne.symm h).elim
  · by_contra he; exact (A.passes ht hz (fun e ↦ he (congrArg some e))).2.1 h

theorem head_packet {x : Fin 7 → X} {t : Fin 3 → X} {z : V} {T : ℕ} (hz : z ∈ A.pool T (tripleSet t)) :
    ∀ a b, A.head x a ≠ A.packet t z b := by
  have hc := (A.rod _ _ (A.entry_mem hz 0)).2.2.2.2
  have hs (j) := (A.rod _ _ (A.entry_mem hz j)).2.2.2.1
  rintro (⟨i,(_|_)⟩|_) (b|b)
  · exact diff_col (A.shade _).2.2 hc (by decide)
  · exact diff_col (A.shade _).2.2 (hs _) (by decide)
  · exact diff_col (A.shade _).2.1 hc (by decide)
  · exact diff_col (A.shade _).2.1 (hs _) (by decide)
  · exact diff_col (A.shade (t 0)).1 hc (by decide)
  · exact diff_col (A.shade (t 0)).1 (hs _) (by decide)

theorem assemble_packets {T : ℕ} (x : Fin 7 → X) (f : Fin 7 → Packet → V)
    (hf : ∀ l, ∃ z ∈ A.pool T (tripleSet (x ∘ rows l)), f l = A.packet (x ∘ rows l) z)
    (hi : Injective (Sum.elim (A.head x) (uncurry f))) : ∃ g : ClosedLift G, (g.role 6,g.role 13) ∈ R := by
  refine assemble _ _ hi (fun i ↦ A.ray (x i)) ?_ ?_
  · intro l j; obtain ⟨z,hz,he⟩ := hf l; rw [he]; have h := A.rod _ _ (A.entry_mem hz j); exact ⟨h.1,h.2.1⟩
  · obtain ⟨z,hz,he⟩ := hf 6; rw [he]; exact (A.rod _ _ (A.entry_mem hz 2)).2.2.1

private theorem spoil_spoke {t : Fin 3 → X} (ht : Injective t) (T : ℕ) (q : V) (i : Fin 3) :
    ((A.pool T (tripleSet t)).filter fun z ↦ A.h z (t i) = q).card ≤ T := by
  obtain ⟨j,hj⟩ := exists_ne i
  by_cases hlow : P3 G q (A.e (t j)) ≤ T
  · refine (card_le_card_of_injOn (t := paths3 G q (A.e (t j))) (fun z ↦ (z,A.h z (t j))) ?_ (fun _ _ _ _ h ↦ congrArg Prod.fst h)).trans hlow
    intro z hz0; obtain ⟨hz,he⟩ := mem_filter.mp hz0; rw [← he]
    have hi := A.rod _ _ (A.entry_mem hz i); have hj' := A.rod _ _ (A.entry_mem hz j)
    exact mem_paths3.mpr ⟨hi.2.1.symm,hj'.2.1,hj'.1.symm,diff_col hi.2.2.2.1 (A.shade _).2.2 (by decide),
      (A.passes ht hz hj.symm).2.1,diff_col hi.2.2.2.2 (A.shade _).2.2 (by decide)⟩
  · rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)]; exact Nat.zero_le _
    intro z hz; obtain ⟨hz,he⟩ := mem_filter.mp hz; exact hlow (he ▸ (A.passes ht hz hj.symm).2.2)

/-- Red means many *eligible* centers. A previous label spoils at most one
center directly and at most `T` choices in each of three spoke positions. -/
theorem fresh {t : Fin 3 → X} (ht : Injective t) (T : ℕ) (hred : limit T ≤ (A.pool T (tripleSet t)).card)
    (B : Finset V) (hb : B.card ≤ 64) : ∃ z ∈ A.pool T (tripleSet t), ∀ a, A.packet t z a ∉ B := by
  by_contra! hno
  let S := A.pool T (tripleSet t)
  let Q (v : V) := (S.filter fun z ↦ z = v) ∪ univ.biUnion (fun i : Fin 3 ↦ S.filter fun z ↦ A.h z (t i) = v)
  have per (v : V) : (Q v).card ≤ 1+3*T := by
    have h₁ : (S.filter (· = v)).card ≤ 1 := (card_le_card (t := {v}) (fun _ hz ↦ mem_singleton.mpr (mem_filter.mp hz).2)).trans_eq (by simp)
    exact (card_union_le ..).trans (Nat.add_le_add h₁ ((card_biUnion_le_card_mul _ _ T (fun i _ ↦ A.spoil_spoke ht T v i)).trans_eq (by simp)))
  have hc := by_cover S B Q _ (by
    intro z hz; obtain ⟨a,ha⟩ := hno z hz; refine ⟨_,ha,?_⟩
    cases a with
    | none => exact mem_union_left _ (mem_filter.mpr ⟨hz,rfl⟩)
    | some i => exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hz,rfl⟩⟩)) (fun v _ ↦ per v)
  have hu : S.card ≤ 64*(1+3*T) := hc.trans (Nat.mul_le_mul_right _ hb)
  change 1 + 64*(1+3*T) ≤ S.card at hred
  omega

theorem red_lift {T : ℕ} (x : Fin 7 → X) (hx : Injective x) (hg : Injective (A.g ∘ x))
    (hr : ∀ i, limit T ≤ (A.pool T (tripleSet (x ∘ rows i))).card) : ∃ g : ClosedLift G, (g.role 6,g.role 13) ∈ R := by
  let : Nonempty V := ⟨A.o⟩
  obtain ⟨f,hf,hi⟩ := Moment.allocate (I := Fin 7) (A := Packet) (A.head x) (A.head_inj hx hg)
    (fun i f ↦ ∃ z ∈ A.pool T (tripleSet (x ∘ rows i)), f = A.packet (x ∘ rows i) z) (by
      intro i B hb; have ht := hx.comp (rows_linear.1 i)
      obtain ⟨z,hz,hs⟩ := A.fresh ht T (hr i) B (hb.trans (by decide))
      exact ⟨_,⟨z,hz,rfl⟩,A.packet_inj ht hz,hs⟩)
  exact A.assemble_packets x f hf hi

/-- Cubic mass forces the appropriate number of *original* entry labels.
Each belongs to at most a degree squared many blocks. -/
theorem mass_upper {d s : ℕ} (hd : ∀ v, deg G v ≤ d) (hs : ∀ z, (A.S z).card ≤ s) :
    ∑ z, ((A.S z).card : ℝ)^3 ≤ (s:ℝ)^2 * (Fintype.card X * (d:ℝ)^2) := by
  have hm : (univ.sigma A.S).card ≤ Fintype.card X*d^2 := by
    refine (by_fibres _ univ (fun w : Σ _ : V, X ↦ w.2) (d^2) (fun _ _ ↦ mem_univ _) ?_).trans_eq (by simp)
    intro x _; refine (card_le_card_of_injOn (t := ball₂ G (A.e x)) Sigma.fst ?_ ?_).trans (ball₂_card hd _)
    · rintro ⟨z,y⟩ hz; simp only [mem_coe,mem_filter,mem_sigma,mem_univ,true_and] at hz
      obtain ⟨hy,rfl⟩ := hz; exact mem_ball₂ (A.rod z y hy).1 (A.rod z y hy).2.1
    · rintro ⟨z,y⟩ ha ⟨u,w⟩ hb he; have e : y = w := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      change z = u at he; subst_vars; rfl
  rw [card_sigma] at hm
  calc _ ≤ ∑ z, (s:ℝ)^2 * (A.S z).card := by
         apply sum_le_sum; intro z _; rw [pow_succ]; gcongr; exact_mod_cast hs z
       _ ≤ _ := by rw [← mul_sum]; gcongr; exact_mod_cast hm

end Board
end
end Shadow713.Marked
