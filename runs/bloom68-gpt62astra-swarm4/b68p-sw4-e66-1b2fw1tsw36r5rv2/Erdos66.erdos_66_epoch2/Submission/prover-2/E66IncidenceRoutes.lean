import Mathlib

/-! Finite partial injections. Only the transitions out of `live` vertices are used;
an extension to a permutation is a convenience for naming the closed orbits. Arms are
indexed by their terminal vertex, in reverse order, from the sink to the source. -/
noncomputable section
namespace E66Incidence
open scoped Classical
structure Routes (V : Type*) where
  live : V → Prop
  σ : Equiv.Perm V

namespace Routes
variable {V : Type*} (D : Routes V)
abbrev Sink := {x : V // ¬ D.live x}

def Trace (t : D.Sink) : ℕ → V → Prop
  | 0, x => x = t.val
  | n+1, x => D.live x ∧ Trace t n (D.σ x)

theorem trace_unique {t s : D.Sink} {m n : ℕ} {x : V}
    (a : D.Trace t m x) (b : D.Trace s n x) : t=s ∧ m=n := by
  induction m generalizing n x with
  | zero =>
    change x=t.val at a; subst x
    cases n with
    | zero => exact ⟨Subtype.ext b,rfl⟩
    | succ n => exact (t.property b.1).elim
  | succ m ih =>
    cases n with
    | zero => change x=s.val at b; subst x; exact (s.property a.1).elim
    | succ n => obtain ⟨hst,hmn⟩ := ih (n := n) a.2 b.2; exact ⟨hst,by omega⟩

theorem trace_inj {t : D.Sink} {n : ℕ} {x y : V} (a : D.Trace t n x) (b : D.Trace t n y) : x=y := by
  induction n generalizing x y with
  | zero => exact a.trans b.symm
  | succ n ih => exact D.σ.injective (ih a.2 b.2)

theorem trace_down {t : D.Sink} {n m : ℕ} (hm : m ≤ n) {x : V} (h : D.Trace t n x) : ∃ y, D.Trace t m y := by
  induction n generalizing x with
  | zero => exact ⟨x,show D.Trace t m x from (by simpa [show m=0 by omega] using h)⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | lt
    · exact ⟨x,h⟩
    · exact ih (by omega) h.2

variable [Fintype V]

theorem trace_bound {t : D.Sink} {n : ℕ} {x : V} (h : D.Trace t n x) : n+1 ≤ Fintype.card V := by
  have E (i : Fin (n+1)) := D.trace_down (m := i.val) (by omega) h
  simpa using Fintype.card_le_of_injective (fun i => (E i).choose) (by
    intro i j eq; change (E i).choose = (E j).choose at eq; apply Fin.ext
    exact (D.trace_unique (eq ▸ (E i).choose_spec) (E j).choose_spec).2)

def len (t : D.Sink) := Nat.findGreatest (fun n => ∃ x, D.Trace t n x) (Fintype.card V)

theorem len_ge {t : D.Sink} {n : ℕ} {x : V} (h : D.Trace t n x) : n ≤ D.len t :=
  Nat.le_findGreatest (by have := D.trace_bound h; omega) ⟨x,h⟩

theorem exists_at (t : D.Sink) (k : Fin (D.len t+1)) : ∃ x, D.Trace t k.val x := by
  have hx : ∃ x, D.Trace t (D.len t) x := Nat.findGreatest_spec (P := fun n => ∃ x, D.Trace t n x) (Nat.zero_le _) ⟨t.val,rfl⟩
  obtain ⟨x,h⟩ := hx; exact D.trace_down (by omega) h

def atArm (t : D.Sink) (k : Fin (D.len t+1)) := (D.exists_at t k).choose

theorem at_trace (t : D.Sink) (k : Fin (D.len t+1)) : D.Trace t k.val (D.atArm t k) := (D.exists_at t k).choose_spec

theorem at_zero (t : D.Sink) : D.atArm t 0 = t.val := D.at_trace t 0

theorem at_succ (t : D.Sink) (k : Fin (D.len t)) :
    D.live (D.atArm t k.succ) ∧ D.σ (D.atArm t k.succ) = D.atArm t k.castSucc := by
  have h := D.at_trace t k.succ
  exact ⟨h.1, D.trace_inj h.2 (D.at_trace t k.castSucc)⟩

theorem at_last (t : D.Sink) : ¬∃ x, D.live x ∧ D.σ x = D.atArm t (Fin.last _) := by
  rintro ⟨x,h,e⟩
  have ht : D.Trace t (D.len t+1) x := ⟨h,e ▸ D.at_trace t (Fin.last _)⟩
  have := D.len_ge ht; omega

theorem arm_inj : Function.Injective (fun z : Σ t : D.Sink, Fin (D.len t+1) => D.atArm z.1 z.2) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ eq
  change D.atArm s i = D.atArm t j at eq
  obtain ⟨rfl,h⟩ := D.trace_unique (eq ▸ D.at_trace s i) (D.at_trace t j)
  rw [Fin.ext h]

/-- Vertices on arms versus the residual, closed part. -/
def OnArm (x : V) := ∃ (t : D.Sink) (k : ℕ), D.Trace t k x

theorem at_iff {x : V} : D.OnArm x ↔ ∃ (t : D.Sink) (k : Fin (D.len t+1)), D.atArm t k = x := by
  constructor
  · rintro ⟨t,k,h⟩
    let i : Fin (D.len t+1) := ⟨k,by have := D.len_ge h; omega⟩
    exact ⟨t,i,D.trace_inj (D.at_trace t i) h⟩
  · rintro ⟨t,k,rfl⟩; exact ⟨t,k,D.at_trace t k⟩

omit [Fintype V] in
theorem live_of_core {x : V} (h : ¬D.OnArm x) : D.live x := by
  by_contra hx; exact h ⟨⟨x,hx⟩,0,rfl⟩

omit [Fintype V] in
theorem core_next {x : V} (h : ¬D.OnArm x) : ¬D.OnArm (D.σ x) := by
  rintro ⟨t,k,hk⟩; exact h ⟨t,k+1,D.live_of_core h,hk⟩

theorem core_same {x y : V} (h : ¬D.OnArm x) (hy : D.σ.SameCycle x y) : ¬D.OnArm y := by
  obtain ⟨n,rfl⟩ := hy.exists_nat_pow_eq
  clear hy
  induction n with
  | zero => exact h
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact D.core_next ih

/-- Distinct orbit sets are the cycle names; this includes fixed points. -/
def Orbit := {s : Finset V // ∃ x, ¬D.OnArm x ∧ ∀ y, y ∈ s ↔ D.σ.SameCycle x y}
instance : Fintype D.Orbit := by unfold Orbit; infer_instance

namespace Orbit
variable {D} (o : D.Orbit)
protected theorem core {x : V} (hx : x ∈ o.val) : ¬D.OnArm x := by
  obtain ⟨r,hr,he⟩ := o.property; exact D.core_same hr ((he x).mp hx)
protected theorem live {x : V} (hx : x ∈ o.val) : D.live x := D.live_of_core (o.core hx)
omit [Fintype V] in
protected theorem same {x y : V} (hx : x ∈ o.val) (hy : y ∈ o.val) : D.σ.SameCycle x y := by
  obtain ⟨r,_,he⟩ := o.property; exact ((he x).mp hx).symm.trans ((he y).mp hy)
omit [Fintype V] in
protected theorem next {x : V} : D.σ x ∈ o.val ↔ x ∈ o.val := by
  obtain ⟨r,_,he⟩ := o.property; rw [he,he,Equiv.Perm.sameCycle_apply_right]
omit [Fintype V] in
protected theorem eq_of_mem {o' : D.Orbit} {x : V} (h : x ∈ o.val) (h' : x ∈ o'.val) : o=o' := by
  obtain ⟨r,_,he⟩ := o.property; obtain ⟨r',_,he'⟩ := o'.property
  have hh := ((he _).mp h).trans ((he' _).mp h').symm
  apply Subtype.ext; ext y; rw [he,he']; exact ⟨hh.symm.trans,hh.trans⟩

abbrev Item := ↥o.val

def perm : Equiv.Perm o.Item := D.σ.subtypePerm fun _ => o.next

omit [Fintype V] in
theorem single : o.perm.IsCycleOn Set.univ :=
  ⟨o.perm.bijective.bijOn_univ,fun x _ y _ => Equiv.Perm.sameCycle_subtypePerm.mpr (o.same x.2 y.2)⟩
end Orbit

def orbitOf {x : V} (hx : ¬D.OnArm x) : D.Orbit :=
  ⟨Finset.univ.filter (D.σ.SameCycle x),x,hx,by simp⟩

theorem mem_orbitOf {x : V} (hx : ¬D.OnArm x) : x ∈ (D.orbitOf hx).val :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,Equiv.Perm.SameCycle.rfl⟩

end Routes
end E66Incidence
