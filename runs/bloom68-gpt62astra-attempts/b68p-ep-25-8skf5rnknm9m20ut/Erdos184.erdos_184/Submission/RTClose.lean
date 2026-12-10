import Submission.RTTrace

/-! Closing a simple core path with a route protected from its interior. -/
namespace EG184.RT
open Finset

private theorem cut (k : List ℕ) (b : ℕ) (r : List ℕ) :
    pe (k ++ b::r) = pe (k++[b]) ∪ pe (b::r) := by
  induction k with
  | nil => simp
  | cons x k ih =>
    cases k with
    | nil => simp [pe_step]
    | cons c k =>
      change pe (x::c::(k ++ b::r)) = pe (x::c::(k++[b])) ∪ pe (b::r)
      rw [pe_step x c _,pe_step x c _,insert_union]
      exact congrArg (insert s(x,c)) ih

private theorem ends_split {q : List ℕ} {a b : ℕ} (h₁ : q.head? = some b) (h₂ : q.getLast? = some a)
    (hne : b ≠ a) : ∃ l, q = (b::l) ++ [a] := by
  have hlen : 2 ≤ q.length := by
    cases q with
    | nil => simp at h₁
    | cons x q => cases q with
      | nil => simp_all
      | cons => simp
  obtain ⟨l,h⟩ := layout hlen
  exact ⟨l,by simpa [start,stop,h₁,h₂] using h⟩

/-- The route may be given just as reachability. Loop deletion within it does
not touch the core path. The absence of a direct core--core route edge ensures
that the simple closing arc has at least two edges. -/
theorem close {p : List ℕ} {A : Finset ℕ} {U : Edges} (hn : p.Nodup) (hl : 2 ≤ p.length)
    (hv : p.toFinset ⊆ A) (hr : Reach U (stop p) (start p))
    (protect : ∀ ⦃x y⦄, s(x,y) ∈ U → x ∈ A → Ends x p ∧ y ∉ A) :
    ∃ Z, Cost Z 1 ∧ pe p ⊆ Z ∧ Z ⊆ pe p ∪ U := by
  obtain ⟨m,hm⟩ := layout hl
  obtain ⟨haA,hbA,ha,hb⟩ := core_info hl hv
  generalize start p = a at *
  generalize stop p = b at *
  have hne : b ≠ a := by
    have h := hn; rw [hm] at h
    exact fun eqn => (List.nodup_cons.mp h).1 (by simp [eqn])
  have ends {x : ℕ} (h : Ends x p) : x = a ∨ x = b := by
    rcases h with h | h
    · exact .inl (Option.some.inj (h.symm.trans ha))
    · exact .inr (Option.some.inj (h.symm.trans hb))
  obtain ⟨q,hq₁,hq₂,hqn,hqv,hqe⟩ := simple_of_reach (D := fun x => x ∈ A → x = a ∨ x = b)
    hr (fun _ => .inl rfl) (fun {_ _} he hx => ends (protect he hx).1)
  obtain ⟨l,hq⟩ := ends_split hq₁ hq₂ hne
  have hqn' : ((b::l)++[a]).Nodup := hq ▸ hqn
  have hn_l := (List.nodup_cons.mp (List.nodup_append.mp hqn').1).2
  have outside (x : ℕ) (hx : x ∈ l) : x ∉ A := by
    intro hA
    have hxq : x ∈ q := by simp [hq,hx]
    rcases hqv x hxq hA with rfl | rfl
    · exact (List.nodup_append.mp hqn').2.2 _ (List.mem_cons_of_mem _ hx) _ (List.mem_singleton_self _) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hqn').1).1 hx
  have hlen : 0 < l.length := by
    by_contra! hh
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have he : s(b,a) ∈ pe q := by simp [hq,pe_step]
    exact (protect (hqe he) hbA).2 haA
  have simple : (p++l).Nodup := List.nodup_append.mpr ⟨hn,hn_l,by
    rintro x hx y hy rfl; exact outside _ hy (hv (List.mem_toFinset.mpr hx))⟩
  have count : 3 ≤ (p++l).length := by rw [List.length_append]; omega
  have edge_eq : ce (p++l) = pe p ∪ pe q := by
    have first : (p++l).take 1 = [a] := by simp [hm]
    rw [ce,first,List.append_assoc,hm,hq]
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using cut (a::m) b (l++[a])
  exact ⟨ce (p++l), .cycle _ simple count, edge_eq ▸ subset_union_left,
    edge_eq ▸ union_subset subset_union_left (hqe.trans subset_union_right)⟩

end EG184.RT
