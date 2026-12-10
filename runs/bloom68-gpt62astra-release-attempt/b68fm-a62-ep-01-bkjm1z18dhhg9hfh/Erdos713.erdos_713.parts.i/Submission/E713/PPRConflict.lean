import Submission.E713.PPRPairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Original-identity conflicts, with incidence counts in the multigraph. -/
namespace Erdos713Partial.Prism.PPR
variable {V I : Type} {G : SimpleGraph V} (s : Entries G I) [Fintype I]
  {h A B C : ℕ} (cap : EntryCap s h A B C)
include cap

omit [Fintype I] in
private theorem mz (t : Bool) (v u : V) :
    num (fun i ↦ move s t i = v ∧ s.z i = u) ≤ A := by
  cases t
  · exact cap.xz _ _
  · exact cap.yz _ _

private theorem mres (t : Bool) (v u : V) :
    num (fun i ↦ move s t i = u ∧ Has s i v) ≤ C := by
  apply (num_mono ?_).trans (cap.res v u)
  rintro i ⟨he,hr⟩; refine ⟨hr,?_⟩; cases t
  · exact Or.inl he
  · exact Or.inr (Or.inl he)

private theorem mxy (t : Bool) (u v : V) :
    num (fun i ↦ move s t i = u ∧ move s (!t) i = v) ≤ B := by
  cases t
  · exact cap.xy _ _
  · exact (num_mono (fun _ hi ↦ And.intro hi.2 hi.1)).trans (cap.xy v u)

/-- At a prescribed source, test a property of the entry on one chosen rail.
After exposing that entry, the other rail has a prescribed mover and letter. -/
private theorem local_cap (x : Node s) (r : Bool) (P : I → Prop) {k : ℕ}
    (hk : num (fun i ↦ move s x.1 i = coord s x r ∧ P i) ≤ k) :
    num (fun e : Arc s ↦ (graph s).src e = x ∧ P (idx s e r)) ≤ k*A := by
  classical
  let S := {e : Arc s // (graph s).src e = x ∧ P (idx s e r)}
  let First := {i : I // move s x.1 i = coord s x r ∧ P i}
  let Next (a : First) := {j : I // move s x.1 j = coord s x (!r) ∧ s.z j = s.z a.1}
  have ht (a : S) : a.1.1 = x.1 := congrArg Sigma.fst a.2.1
  have hm (a : S) (q : Bool) : move s x.1 (idx s a.1 q) = coord s x q := by
    rw [← ht a]; exact congrArg (fun y ↦ coord s y q) a.2.1
  let pack (a : S) : Σ i : First, Next i :=
    ⟨⟨idx s a.1 r,hm a r,a.2.2⟩,idx s a.1 (!r),hm a (!r),
      (rail_letter s a.1 (!r)).trans (rail_letter s a.1 r).symm⟩
  have hi : Function.Injective pack := by
    intro a b hab
    have h₁ : idx s a.1 r = idx s b.1 r := congrArg (fun u ↦ u.1.1) hab
    have h₂ : idx s a.1 (!r) = idx s b.1 (!r) := congrArg (fun u ↦ u.2.1) hab
    apply Subtype.ext; apply Prod.ext ((ht a).trans (ht b).symm); apply Subtype.ext
    cases r
    · exact Prod.ext h₁ h₂
    · exact Prod.ext h₂ h₁
  exact (Nat.card_le_card_of_injective pack hi).trans ((sigma_bound Next
    (fun i ↦ mz s cap x.1 (coord s x (!r)) (s.z i.1))).trans (Nat.mul_le_mul_right _ hk))

private theorem edge_cap (x : Node s) (f : Arc s) :
    num (fun e ↦ (graph s).src e = x ∧ edgeHit s e f) ≤ 17*A*(A+B+C) := by
  classical
  let L (e : Arc s) := (graph s).src e = x ∧ letter s e = letter s f
  let R (e : Arc s) := (graph s).src e = x ∧ ∃ r q, Touch s (idx s e r) (idx s f q)
  have hu : num (fun e ↦ (graph s).src e = x ∧ edgeHit s e f) ≤ num L + num R :=
    (num_mono (fun _ he ↦ he.2.elim (fun hl ↦ Or.inl ⟨he.1,hl⟩) (fun hr ↦ Or.inr ⟨he.1,hr⟩))).trans num_or
  have hl : num L ≤ A*A := local_cap s cap x false (fun i ↦ s.z i = letter s f) (mz s cap _ _ _)
  let test (t : Bool × Bool × Bool × Bool) (e : Arc s) := (graph s).src e = x ∧
    Has s (idx s e t.1) (s.pal (idx s f t.2.1) t.2.2.1 t.2.2.2)
  have hc (t) : num (test t) ≤ C*A := local_cap s cap x t.1 _ (mres s cap _ _ _)
  have hr := num_cover (p := R) test (by
    rintro e ⟨hx,r,q,b,k,hh⟩; exact ⟨(r,q,b,k),hx,hh⟩) hc
  have hr' : num R ≤ 16*(C*A) := by simpa [Nat.card_eq_fintype_card] using hr
  exact hu.trans ((Nat.add_le_add hl hr').trans (by nlinarith only [Nat.zero_le (A*A), Nat.zero_le (A*B),Nat.zero_le (A*C)]))

private theorem vert_cap (x y : Node s) :
    num (fun e ↦ (graph s).src e = x ∧ vertHit s ((graph s).dst e) y) ≤ 17*A*(A+B+C) := by
  classical
  let test (t : Bool × Bool) (e : Arc s) := (graph s).src e = x ∧
    move s (!x.1) (idx s e t.1) = coord s y t.2
  have hc (t) : num (test t) ≤ B*A := local_cap s cap x t.1 _ (mxy s cap _ _ _)
  have hr := num_cover (p := fun e ↦ (graph s).src e = x ∧ vertHit s ((graph s).dst e) y) test (by
    rintro e ⟨hx,r,q,hh⟩; refine ⟨(r,q),hx,?_⟩
    change move s (!x.1) (idx s e r) = coord s y q
    rw [← show e.1 = x.1 from congrArg Sigma.fst hx]; exact hh) hc
  have hr' : num (fun e ↦ (graph s).src e = x ∧ vertHit s ((graph s).dst e) y) ≤ 4*(B*A) := by simpa [Nat.card_eq_fintype_card] using hr
  exact hr'.trans (by nlinarith only [Nat.zero_le (A*A),Nat.zero_le (A*B),Nat.zero_le (A*C)])

def conflicts : Conflicts (graph s) (17*A*(A+B+C)) where
  edge := edgeHit s
  vert := vertHit s
  edge_symm := by
    rintro e f (hz | ⟨r,q,hr⟩)
    · exact Or.inl hz.symm
    · exact Or.inr ⟨q,r,touch_symm s hr⟩
  vert_symm := by rintro x y ⟨r,q,hh⟩; exact ⟨q,r,hh.symm⟩
  rev_iff _ _ := Iff.rfl
  ec := edge_cap s cap
  vc := vert_cap s cap

end Erdos713Partial.Prism.PPR
