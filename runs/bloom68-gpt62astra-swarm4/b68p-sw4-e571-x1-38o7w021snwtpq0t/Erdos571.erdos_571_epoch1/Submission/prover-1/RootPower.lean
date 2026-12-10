import Submission.Sunflower
import Submission.TreeCount

/-! # From many rooted tree extensions to a power with a possibly enlarged root set -/

open SimpleGraph Finset Fintype Function
open Erdos571.TreeCount

namespace Erdos571.RootPower

abbrev Vert {J : Type*} (s : Finset J) (t : ℕ) := (↑s) ⊕ (Fin t × {j : J // j ∉ s})

def forget {J : Type*} {s : Finset J} {t : ℕ} : Vert s t → J := Sum.elim Subtype.val (Subtype.val ∘ Prod.snd)

noncomputable def layer {J : Type*} (s : Finset J) {t : ℕ} (i : Fin t) (v : J) : Vert s t :=
  open Classical in if h : v ∈ s then Sum.inl ⟨v,h⟩ else Sum.inr (i,⟨v,h⟩)

@[simp] lemma forget_layer {J : Type*} (s : Finset J) {t : ℕ} (i : Fin t) (v : J) :
    forget (layer s i v) = v := by classical unfold layer; split <;> rfl

/-- Distinct copies of `H` are vertex-disjoint except for the marked vertices `s`. -/
def graph {J : Type*} (H : SimpleGraph J) (s : Finset J) (t : ℕ) : SimpleGraph (Vert s t) where
  Adj a b := ∃ (i : Fin t) (u v : J), H.Adj u v ∧ layer s i u = a ∧ layer s i v = b
  symm.symm _ _ := fun ⟨i,u,v,hv,hu,hw⟩ ↦ ⟨i,v,u,hv.symm,hw,hu⟩
  loopless.irrefl a := fun ⟨i,u,v,hv,hu,hw⟩ ↦ hv.ne (by simpa using congrArg forget (hu.trans hw.symm))

def forgetHom {J : Type*} (H : SimpleGraph J) (s : Finset J) (t : ℕ) :
    graph H s t →g H where
  toFun := forget
  map_rel' := fun ⟨i,u,v,hv,hu,hw⟩ ↦ by rw [← hu, ← hw]; simpa using hv

theorem isBipartite {J : Type*} {H : SimpleGraph J} (s : Finset J) (t : ℕ) (h : H.IsBipartite) :
    (graph H s t).IsBipartite := h.of_hom (forgetHom H s t)

lemma map_to_host {V J : Type*} {T : SimpleGraph J} {G : SimpleGraph V} {s : Finset J} {t : ℕ}
    (ht : 0 < t) (f : Fin t → J ↪ V)
    (hadj : ∀ i u v, T.Adj u v → G.Adj (f i u) (f i v))
    (hker : ∀ i j, i ≠ j → ∀ u v, f i u = f j v ↔ u = v ∧ u ∈ s) : graph T s t ⊑ G := by
  let i₀ : Fin t := ⟨0,ht⟩
  let proj : Vert s t → V := Sum.elim (fun a ↦ f i₀ a.val) (fun ⟨i,a⟩ ↦ f i a.val)
  have eq {i j : Fin t} {u v : J} (h : f i u = f j v) : u = v := by
    by_cases hij : i = j
    · subst_vars; exact (f _).injective h
    · exact ((hker _ _ hij _ _).mp h).1
  have proj_lay (i : Fin t) (u : J) : proj (layer s i u) = f i u := by
    classical
    unfold layer
    split_ifs with hu
    · dsimp only [proj, Sum.elim_inl]
      by_cases h : i₀=i
      · rw [h]
      · exact (hker _ _ h _ _).mpr ⟨rfl,hu⟩
    · rfl
  have hi : Injective proj := by
    intro a b hab
    rcases a with ⟨a,ha⟩|⟨i,a,ha⟩ <;> rcases b with ⟨b,hb⟩|⟨j,b,hb⟩ <;> dsimp [proj] at hab
    · have := eq hab; subst_vars; rfl
    · have := eq hab; subst_vars; contradiction
    · have := eq hab; subst_vars; contradiction
    · have := eq hab; subst_vars
      have hij : i=j := by by_contra h; exact hb (((hker i j h _ _).mp hab).2)
      subst_vars; rfl
  exact ⟨⟨⟨proj, fun ⟨i,u,v,h,hu,hv⟩ ↦ by rw [←hu,←hv,proj_lay,proj_lay]; exact hadj i u v h⟩,hi⟩⟩

/-- The explicit simple graph of an ordered tree. -/
def orderedTree (p : Parents) (b : ℕ) : SimpleGraph (Fin (b+1)) :=
  SimpleGraph.fromRel fun u v ↦ ∃ i : Fin b, u.val = p i ∧ v = i.succ

/-- Parity of depth in the parent ordering. -/
def parity (p : Parents) : ℕ → Bool
  | 0 => false
  | i+1 => !(parity p (p i))
termination_by j => j

lemma orderedTree_isBipartite (p : Parents) (b : ℕ) : (orderedTree p b).IsBipartite := by
  let col : (orderedTree p b).Coloring Bool := Coloring.mk (fun i ↦ parity p i) (by
    rintro u v ⟨_,h|h⟩
    · obtain ⟨i,hu,rfl⟩ := h
      change parity p u ≠ parity p (i.val+1)
      rw [parity,hu]
      cases parity p (p i) <;> decide
    · obtain ⟨i,hv,rfl⟩ := h
      change parity p (i.val+1) ≠ parity p v
      rw [parity,hv]
      cases parity p (p i) <;> decide)
  simpa using col.colorable

theorem tree_map {V : Type*} {G : SimpleGraph V} (p : Parents) (b : ℕ) (f : Placements p G b)
    {u v} (h : (orderedTree p b).Adj u v) : G.Adj (f.val u) (f.val v) := by
  have hp := (good_parent_iff _ _ _ _).mp f.prop
  obtain ⟨_,h | h⟩ := h
  · obtain ⟨i,hu,rfl⟩ := h
    convert hp i using 1; exact congrArg f.val (Fin.ext hu)
  · obtain ⟨i,hv,rfl⟩ := h
    convert (hp i).symm using 1; exact congrArg f.val (Fin.ext hv)

/-- Dense graphs contain the desired rooted power *or a power in which more roots stay fixed*.
The set of all possible root masks `s` in this statement is finite. -/
theorem power_family_upper (p : Parents)
    {b r k : ℕ} (hb : 0<b) (hk : 3 ≤ k) (root : Fin (r+1) → Fin (b+1)) :
    ∃ C : ℝ, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      C*(card V:ℝ)^(1+(r:ℝ)/b) < #G.edgeFinset →
      ∃ s : Finset (Fin (b+1)), (∀ i, root i ∈ s) ∧ s ≠ univ ∧ graph (orderedTree p b) s k ⊑ G := by
  classical
  obtain ⟨N,hN⟩ := Sunflower.labelled (J := Fin (b+1)) k hk
  use 2*N+b
  intro V _ _ G _ h
  obtain ⟨x,emb,rootEq⟩ := sharedRoots_of_many_edges (t := N) p G hb root h
  obtain ⟨g,s,hs⟩ := hN fun i ↦ (emb i).val
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
  refine ⟨s, fun j ↦ ((hs hne _ _).mp ((rootEq _ _).trans (rootEq _ _).symm)).2, ?_,
    map_to_host (by omega) (fun i ↦ (emb (g i)).val) (fun i _ _ ↦ tree_map _ _ _) (fun _ _ hij _ _ ↦ hs hij _ _)⟩
  intro he
  have hemb : emb (g i₀) = emb (g i₁) := by
    apply Subtype.ext
    ext a
    exact (hs hne a a).mpr ⟨rfl, he ▸ mem_univ _⟩
  exact hne (g.injective (emb.injective hemb))

end Erdos571.RootPower
