import Submission.PRPath

/-! Read an interval of an indexed path as a list, with the `ce` convention
of `Basic` for its closing edge. -/
namespace EG184.PR

variable {V : Finset ℕ} {E : Edges} {q : Word} {a m n x : ℕ}

private def rest (q : Word) (a m : ℕ) : List ℕ :=
  match m with
  | 0 => []
  | m+1 => q (a+1) :: rest q (a+1) m

def segment (q : Word) (a m : ℕ) := q a :: rest q a m

private theorem segment_zero : segment q a 0 = [q a] := rfl
private theorem segment_succ : segment q a (m+1) = q a :: segment q (a+1) m := rfl

theorem length_segment (q : Word) (a m : ℕ) : (segment q a m).length = m+1 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [segment_succ, List.length_cons, ih]

theorem mem_segment : x ∈ segment q a m ↔ ∃ i, a ≤ i ∧ i ≤ a+m ∧ q i = x := by
  induction m generalizing a with
  | zero =>
    rw [segment_zero, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨a, le_rfl, by omega, rfl⟩
    · rintro ⟨i, h₁, h₂, he⟩
      obtain rfl : i = a := by omega
      exact he.symm
  | succ m ih =>
    rw [segment_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, h₁, h₂, he⟩)
      · exact ⟨a, le_rfl, by omega, rfl⟩
      · exact ⟨i, by omega, by omega, he⟩
    · rintro ⟨i, h₁, h₂, he⟩
      rcases h₁.eq_or_lt with rfl | h₁
      · exact .inl he.symm
      · exact .inr ⟨i, by omega, by omega, he⟩

theorem Path.segment_nodup (hq : Path V E n q) (a m : ℕ) (hb : a+m ≤ n) :
    (segment q a m).Nodup := by
  induction m generalizing a with
  | zero => simp [segment_zero]
  | succ m ih =>
    rw [segment_succ, List.nodup_cons]
    refine ⟨?_, ih (a+1) (by omega)⟩
    intro hm
    obtain ⟨i, h₁, h₂, he⟩ := mem_segment.mp hm
    have := hq.simple (by omega : i ≤ n) (by omega : a ≤ n) he
    omega

private theorem pe_step (a b : ℕ) (l : List ℕ) :
    pe (a :: b :: l) = insert s(a,b) (pe (b :: l)) := List.toFinset_cons

private theorem Path.segment_links (hq : Path V E n q) (a m w : ℕ) (hb : a+m ≤ n)
    (hc : s(q (a+m),w) ∈ E) : pe (segment q a m ++ [w]) ⊆ E := by
  induction m generalizing a with
  | zero => simpa [segment_zero, pe] using hc
  | succ m ih =>
    change pe (q a :: q (a+1) :: (rest q (a+1) m ++ [w])) ⊆ E
    rw [pe_step]
    refine Finset.insert_subset (hq.link a (by omega)) (ih (a+1) (by omega) ?_)
    rwa [show a+1+m = a+(m+1) by omega]

theorem Path.segment_ce (hq : Path V E n q) (a m : ℕ) (hb : a+m ≤ n)
    (hc : s(q (a+m),q a) ∈ E) : ce (segment q a m) ⊆ E :=
  hq.segment_links a m (q a) hb hc

end EG184.PR
