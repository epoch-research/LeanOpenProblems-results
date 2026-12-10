import Submission.E713.PRVSample
import Submission.E713.PRVPalette
import Submission.E713.PRVWalk

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A single rail in independent moving coordinates. At a covered edge the
other endpoint is recovered from either endpoint and its label. To separate
a point from a witness it suffices to expose an endpoint of the witness's
edge outside the point support (or use looplessness on its own triple). -/
noncomputable section
open SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PRV

structure Clean {X : Type} [Fintype X] {G : SimpleGraph X} {t : Table X} (cl : Closed G t)
    (m : Rail X) : Prop where
  edge : ∀ j, t.dom (m j) (m (j+1))
  pts : Function.Injective (point t m)
  cols : Function.Injective (fun p : Ix × Bool ↦ wit cl m p.1 p.2)
  rc : ∀ r j b, point t m r ≠ wit cl m j b

variable {hs : Hosts} (h : Covered hs) (ht : Thin hs)

lemma edge_full (j : Ix) : UA (fun i (m : Rail (V hs i)) ↦ (h.t i).dom (m j) (m (j+1))) :=
  pair_coords h.cover (next_ne j)

private lemma disj_coord (j k : Ix) : k ≠ j ∨ k ≠ j+1 := by
  by_cases n : k = j
  · exact Or.inr (n ▸ (next_ne j).symm)
  · exact Or.inl n

private lemma away_label {j k : Ix} (n : k ≠ j ∧ k+1 ≠ j) (i : ℕ) :
    Away j (fun m ↦ label (h.t i) m k) :=
  away₂ (fun x y ↦ (h.t i).tr x y) (away_eval n.1) (away_eval n.2)

private lemma away_wit {j k : Ix} (n : k ≠ j ∧ k+1 ≠ j) (i : ℕ) (b : Bool) :
    Away j (fun m ↦ wit (h.closed i) m k b) :=
  away₂ (fun x y ↦ pal (h.closed i) x y b) (away_eval n.1) (away_eval n.2)

private lemma label_ne (j : Ix) (F : ∀ i, Rail (V hs i) → V hs i)
    (hf : (∀ i, Away j (F i)) ∨ (∀ i, Away (j+1) (F i))) :
    UA (fun i m ↦ label (h.t i) m j ≠ F i m) := by
  rcases hf with h₀ | h₁
  · let T i (m : Rail (V hs i)) := (h.t i).tr (m (j+1)) (F i m)
    have ha i : Away j (T i) := away₂ (fun x y ↦ (h.t i).tr x y) (away_eval (next_ne j)) (h₀ i)
    apply ((exposed_ne j (j+1) (next_ne j) T ha).and (edge_full h j)).mono
    rintro i m ⟨hm,hd⟩ eq; apply hm; dsimp [T]; rw [← eq]
    unfold label; rw [(h.t i).comm hd, (h.t i).inv]
  · let T i (m : Rail (V hs i)) := (h.t i).tr (m j) (F i m)
    have ha i : Away (j+1) (T i) := away₂ (fun x y ↦ (h.t i).tr x y) (away_eval (next_ne j).symm) (h₁ i)
    apply (exposed_ne (j+1) j (next_ne j).symm T ha).mono
    intro i m hm eq; apply hm; dsimp [T]; rw [← eq]; exact ((h.t i).inv _ _).symm

private lemma label_ne_mover (j k : Ix) : UA (fun i m ↦ label (h.t i) m j ≠ m k) := by
  apply label_ne; rcases disj_coord j k with n | n
  · exact Or.inl (fun _ ↦ away_eval n)
  · exact Or.inr (fun _ ↦ away_eval n)

private lemma points_full : UA (fun i m ↦ Function.Injective (point (h.t i) m)) := by
  apply full_inj; rintro (j|j) (k|k) n
  · have nk : k ≠ j := fun e ↦ n (congrArg Sum.inl e.symm)
    exact exposed_ne j k nk (fun _ m ↦ m k) (fun _ ↦ away_eval nk)
  · exact (label_ne_mover h k j).mono fun _ _ he ↦ he.symm
  · exact label_ne_mover h j k
  · apply label_ne; rcases exclusive (fun e ↦ n (congrArg Sum.inr e)) with he | he
    · exact Or.inl (away_label h ⟨he.1.symm,he.2.symm⟩)
    · exact Or.inr (away_label h ⟨he.1.symm,he.2.symm⟩)

include ht

private lemma wit_ne (j : Ix) (F : ∀ i, Rail (V hs i) → V hs i)
    (hf : (∀ i, Away j (F i)) ∨ (∀ i, Away (j+1) (F i))) (b : Bool) :
    UA (fun i m ↦ F i m ≠ wit (h.closed i) m j b) := by
  rcases hf with h₀ | h₁
  · apply ((exposed_nonadj ht j (j+1) (next_ne j) F h₀).and (edge_full h j)).mono
    rintro i m ⟨hn,hd⟩ eq; apply hn; rw [eq]; exact (pal_adj (h.closed i) hd b).1.symm
  · apply ((exposed_nonadj ht (j+1) j (next_ne j).symm F h₁).and (edge_full h j)).mono
    rintro i m ⟨hn,hd⟩ eq; apply hn; rw [eq]; exact (pal_adj (h.closed i) hd b).2.symm

private lemma columns_full : UA (fun i m ↦ Function.Injective (fun p : Ix × Bool ↦ wit (h.closed i) m p.1 p.2)) := by
  apply full_inj; rintro ⟨k,a⟩ ⟨j,b⟩ n; by_cases he : k = j
  · subst k; apply (edge_full h j).mono; intro i m hd eq
    exact n (congrArg (Prod.mk j) (pal_inj (h.closed i) hd eq))
  · apply wit_ne h ht; rcases exclusive (Ne.symm he) with u | u
    · exact Or.inl (fun i ↦ away_wit h ⟨u.1.symm,u.2.symm⟩ i a)
    · exact Or.inr (fun i ↦ away_wit h ⟨u.1.symm,u.2.symm⟩ i a)

private lemma disjoint_full (r : Ix ⊕ Ix) (j : Ix) (b : Bool) :
    UA (fun i m ↦ point (h.t i) m r ≠ wit (h.closed i) m j b) := by
  rcases r with k | k
  · apply wit_ne h ht; rcases disj_coord j k with n | n
    · exact Or.inl (fun _ ↦ away_eval n)
    · exact Or.inr (fun _ ↦ away_eval n)
  · by_cases he : j = k
    · subst k; apply (edge_full h j).mono; intro i m hd
      have hw := pal_adj (h.closed i) hd b
      exact ((h.closed i).complete hd hw.1 hw.2).ne
    · apply wit_ne h ht; rcases exclusive he with u | u
      · exact Or.inl (away_label h ⟨u.1.symm,u.2.symm⟩)
      · exact Or.inr (away_label h ⟨u.1.symm,u.2.symm⟩)

lemma clean_full : UA (fun i m ↦ Clean (h.closed i) m) := by
  have hr := full_all fun r ↦ full_all fun j ↦ full_all fun b ↦ disjoint_full h ht r j b
  exact ((((full_all (edge_full h)).and (points_full h)).and (columns_full h ht)).and hr).mono
    fun _ _ ⟨⟨⟨e,p⟩,c⟩,d⟩ ↦ ⟨e,p,c,d⟩

structure Success {X : Type} [Fintype X] {G : SimpleGraph X} {t : Table X} (cl : Closed G t)
    (w : Word 63 X) (a : X) : Prop extends Clean cl (moves t w a) where
  shared : ∀ j : Fin 63, label t (moves t w a) j.castSucc = w j

lemma success_full : UA (fun i (p : Word 63 (V hs i) × V hs i) ↦ Success (h.closed i) p.1 p.2) := by
  apply (ua_comp_equiv_iff (fun i ↦ coding (h.t i) 63) _).mp
  apply (clean_full h ht).mono; intro i m hm
  change Success _ (encode (h.t i) m).1 (encode (h.t i) m).2
  have he := moves_encode (h.t i) m hm.edge
  exact ⟨he.symm ▸ hm, fun j ↦ he.symm ▸ label_encode _ m j⟩

/-- The ordered cross tests. In particular there is no test comparing two
last labels, and no claim that a last label is injective in the start. -/
structure Across {X : Type} [Fintype X] {G : SimpleGraph X} {t : Table X} (cl : Closed G t)
    (m m' : Rail X) : Prop where
  pm : ∀ r j, point t m r ≠ m' j
  rc : ∀ r j b, point t m r ≠ wit cl m' j b
  cc : ∀ j b k c, wit cl m j b ≠ wit cl m' k c

end Erdos713Partial.Prism.PRV
