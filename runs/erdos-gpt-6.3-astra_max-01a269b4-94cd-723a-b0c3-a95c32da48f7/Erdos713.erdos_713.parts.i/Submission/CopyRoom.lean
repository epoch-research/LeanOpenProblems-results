import Submission.Calculus

/-! Conditioning, changing the fixed parameters of a replica, and basic
rules of the copy calculus. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ}
    {f : V → V} {A B C : Finset V}

lemma Replica.restrict (R : Replica G d f) (h : ∀ x ∈ A, f x = x) :
    Replica G (relD d A) f := by
  have ha : A.image f = A := by rw [image_congr (fun x hx => h x hx), image_id']
  refine ⟨R.inj, R.adj, fun U => ?_⟩
  have g := R.dim (U ∪ A)
  rw [image_union, ha] at g
  exact congrArg (fun x => x - d A) g

lemma CopyOver.restrict (h : CopyOver G d (A ∪ C) B f) :
    CopyOver G (relD d C) A B f := by
  refine ⟨h.toReplica.restrict (fun x hx => h.fix _ (mem_union_right _ hx)),
    (fun x hx => h.fix _ (mem_union_left _ hx)), fun T => ?_⟩
  dcalc [h.fresh T]

lemma CopyOver.drop (h : CopyOver G d (A ∪ C) B f) (D : IsDim d) (hc : d C = 0) :
    CopyOver G d A B f := by
  refine ⟨h.toReplica, fun x hx => h.fix x (mem_union_left _ hx), fun T => ?_⟩
  dcalc [h.fresh T, D.null_union hc (T.image f ∪ (A ∪ B)), D.null_union hc (A ∪ B),
    D.null_union hc (T ∪ A), D.null_union hc A]

lemma Room.relRoom (R : Room G d) (S : Finset V) : Room G (relD d S) := by
  refine ⟨R.rel S, fun A B => ?_, ?_⟩
  · obtain ⟨f,hf⟩ := R.replicate (A ∪ S) B
    exact ⟨f,hf.restrict⟩
  intro k hk L M hne x y hx hy hxy hcar hon h
  apply R.locked k hk L M hne x y hx hy hxy hcar hon
  intro s b
  obtain ⟨a,hv,h0,hk',hfree⟩ := h s b
  refine ⟨a,hv,h0,hk',fun i w hw => ?_⟩
  let A := insert L (insert M (bank (a.side k i)))
  have hf : relD d S A < relD d S (insert w A) := hfree i w hw
  change d A < d (insert w A)
  dcalc [hf,R.dr1 w (subset_union_left (s₁:=A) (s₂:=S))]

lemma Room.copyFix (R : Room G d) (A B : Finset V) (hc : d C = 0) :
    ∃ f, CopyOver G d A B f ∧ ∀ x ∈ C, f x = x := by
  obtain ⟨f,h⟩ := R.replicate (A ∪ C) B
  exact ⟨f,h.drop R.toIsDim hc,fun x hx => h.fix x (mem_union_right _ hx)⟩

lemma Room.copyLM (R : Room G d) (A B : Finset V) {L M : V} (hc : d {L,M} = 0) :
    ∃ f, CopyOver G d A B f ∧ f L = L ∧ f M = M := by
  obtain ⟨f,h,hf⟩ := R.copyFix A B hc
  exact ⟨f,h,hf L (by simp),hf M (by simp)⟩

lemma CopyOver.fix_image (h : CopyOver G d A B f) (h' : C ⊆ A) : C.image f = C := by
  rw [image_congr (fun i hi => h.fix i (h' hi)), image_id']

lemma CopyOver.fresh1 (h : CopyOver G d A B f) (x : V) :
    d (insert (f x) (A ∪ B)) - d (A ∪ B) = d (insert x A) - d A := by
  simpa only [image_singleton, singleton_union] using h.fresh {x}

lemma CopyOver.middle (h : CopyOver G d A B f) (D : IsDim d) (T : Finset V)
    (h₁ : A ⊆ C) (h₂ : C ⊆ A ∪ B) :
    d (T.image f ∪ C) - d C = d (T ∪ A) - d A := by
  have e := h.dim (T ∪ A)
  rw [image_union, h.fix_image (Subset.refl _)] at e
  linarith only [h.fresh T,e,D.dr (T.image f) h₁,D.dr (T.image f) h₂]

lemma CopyOver.fresh_empty (h : CopyOver G d ∅ B f) (D : IsDim d) (T : Finset V) :
    d (T.image f ∪ B) = d T + d B := by dcalc [h.fresh T,D.empty]

end EP713
