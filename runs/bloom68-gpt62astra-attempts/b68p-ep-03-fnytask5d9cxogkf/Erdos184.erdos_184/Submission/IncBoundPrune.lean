import Submission.Targets

/-! Elementary path-list identities and amortized removal of long circuits. -/
namespace EG.IncTools
open Finset
variable {V : Type*} [DecidableEq V]

@[simp] theorem mem_nbr [Fintype V] {E : Ed V} {v w : V} : w ∈ nbr E v ↔ s(v,w) ∈ E := by simp [nbr]

@[simp] theorem ed_cons_cons (a b : V) (t : List V) :
    ed (a::b::t) = insert s(a,b) (ed (b::t)) := by simp [ed,links]

omit [DecidableEq V] in
private theorem split_links (l : List V) (a : V) (r : List V) :
    links (l ++ a :: r) = links (l ++ [a]) ++ links (a::r) := by
  induction l with
  | nil => rfl
  | cons b l ih => cases l with
    | nil => rfl
    | cons c l => exact congrArg (List.cons s(b,c)) ih

theorem ed_at (l : List V) (a : V) (r : List V) :
    ed (l ++ a :: r) = ed (l ++ [a]) ∪ ed (a::r) := by simp [ed,split_links l a r]

/-- The largest possible residual circuit has fewer than `d` edges. -/
def Short (E : Ed V) (d : ℕ) : Prop := ∀ H ⊆ E, Circuit H → H.card < d

theorem delete_long (d : ℕ) (hd : 0 < d) (E : Ed V) :
    ∃ F ⊆ E, ∃ k, Pay (E \ F) k ∧ k*d ≤ E.card ∧ Short F d := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hs : Short E d
    · exact ⟨E,Subset.rfl,0,by simpa using (Pay.empty (V := V)),by simp,hs⟩
    unfold Short at hs; push Not at hs
    obtain ⟨H,hH,hc,hlen⟩ := hs
    have hcard := card_sdiff_add_card_eq_card hH
    have hlt : E \ H ⊂ E := ssubset_of_subset_of_ne sdiff_subset (fun hh => by rw [hh] at hcard; omega)
    obtain ⟨F,hF,k,hpay,hk,hs⟩ := ih _ hlt
    have heq : H ∪ ((E \ H) \ F) = E \ F := by
      ext e; have h₁ : e ∈ H → e ∈ E := fun h => hH h
      have h₂ : e ∈ F → e ∈ E ∧ e ∉ H := fun h => mem_sdiff.mp (hF h)
      simp only [mem_union,mem_sdiff]; tauto
    exact ⟨F,hF.trans sdiff_subset,1+k,heq ▸ (Pay.cycle hc).add hpay (disjoint_sdiff.mono_right sdiff_subset),
      by rw [Nat.add_mul,one_mul]; omega,hs⟩

end EG.IncTools
