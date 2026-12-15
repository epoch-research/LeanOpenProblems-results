import Submission.ThetaFamilyPath

/-!
# Parity classes and degrees of theta powers

The natural alternating coloring of the path copies is well defined even
at the common endpoints.  Every internal theta vertex has degree two, and
each terminal has degree exactly the number of threads.  These structural
facts hold for all path lengths and are useful in embedding arguments.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamily

/-- The vertices at even distance from the first terminal. -/
noncomputable def evenVertices (k : ℕ) (hk : 2 ≤ k) (p : ℕ) : Finset (ThetaVertex k p) :=
  univ.filter fun x => ∃ (i : Fin p) (u : Fin (k+1)),
    u.val % 2 = 0 ∧ thread k hk p i u = x

@[simp] theorem thread_mem_evenVertices (k : ℕ) (hk : 2 ≤ k) (p : ℕ)
    (i : Fin p) (u : Fin (k+1)) :
    thread k hk p i u ∈ evenVertices k hk p ↔ u.val % 2 = 0 := by
  simp only [evenVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, v, hv, heq⟩
    have h := (thread_eq_iff k hk p j i v u).mp heq
    simpa only [h.1] using hv
  · intro hu
    exact ⟨i, u, hu, rfl⟩

/-- Every edge crosses the alternating parity partition. -/
theorem evenVertices_cross (k : ℕ) (hk : 2 ≤ k) (p : ℕ)
    {x y : ThetaVertex k p} (hxy : (theta k hk p).Adj x y) :
    x ∈ evenVertices k hk p ↔ y ∉ evenVertices k hk p := by
  obtain ⟨i, u, v, huv, rfl, rfl⟩ := (theta_adj_iff k hk p x y).mp hxy
  rw [thread_mem_evenVertices, thread_mem_evenVertices]
  rw [SimpleGraph.pathGraph_adj] at huv
  omega

/-- A convenient choice of first terminal for a positive number of paths. -/
noncomputable def firstTerminal (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    ThetaVertex k p := thread k hk p ⟨0, hp⟩ ⟨0, by omega⟩

/-- A convenient choice of second terminal for a positive number of paths. -/
noncomputable def lastTerminal (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    ThetaVertex k p := thread k hk p ⟨0, hp⟩ ⟨k, by omega⟩

@[simp] theorem firstTerminal_mem_evenVertices (k : ℕ) (hk : 2 ≤ k)
    (p : ℕ) (hp : 0 < p) : firstTerminal k hk p hp ∈ evenVertices k hk p := by
  simp [firstTerminal]

/-- The position immediately before an internal path vertex. -/
def before (k : ℕ) (hk : 2 ≤ k) (u : Fin (k+1)) : Fin (k+1) :=
  ⟨u.val - 1, by have := u.isLt; omega⟩

/-- The position immediately after a non-final path vertex. -/
def after (k : ℕ) (hk : 2 ≤ k) (u : Fin (k+1)) (hu : u.val < k) : Fin (k+1) :=
  ⟨u.val + 1, by omega⟩

/-- Internal vertices have precisely their preceding and following
vertices as neighbors, even in the union of all threads. -/
theorem internal_neighborFinset (k : ℕ) (hk : 2 ≤ k) (p : ℕ)
    (i : Fin p) (u : Fin (k+1)) (hu0 : 0 < u.val) (huk : u.val < k) :
    (theta k hk p).neighborFinset (thread k hk p i u) =
      {thread k hk p i (before k hk u), thread k hk p i (after k hk u huk)} := by
  classical
  ext x
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨j, a, b, hab, ha, hb⟩ :=
      (theta_adj_iff k hk p _ _).mp hx
    have heq := (thread_eq_iff k hk p j i a u).mp ha
    have hindex : j = i := by
      rcases heq.2 with hends | hji
      · rw [heq.1] at hends
        omega
      · exact hji
    have haeq : a = u := heq.1
    subst a
    subst j
    rw [SimpleGraph.pathGraph_adj] at hab
    have hbpos : b = before k hk u ∨ b = after k hk u huk := by
      by_cases hnext : b = after k hk u huk
      · exact Or.inr hnext
      · left
        apply Fin.ext
        dsimp [before]
        have hbne : b.val ≠ u.val + 1 := by
          intro he
          apply hnext
          exact Fin.ext he
        omega
    rcases hbpos with rfl | rfl
    · exact Or.inl hb.symm
    · exact Or.inr hb.symm
  · rintro (rfl | rfl)
    · apply (theta_adj_iff k hk p _ _).mpr
      refine ⟨i, u, before k hk u, ?_, rfl, rfl⟩
      rw [SimpleGraph.pathGraph_adj]
      dsimp [before]
      omega
    · apply (theta_adj_iff k hk p _ _).mpr
      refine ⟨i, u, after k hk u huk, ?_, rfl, rfl⟩
      rw [SimpleGraph.pathGraph_adj]
      dsimp [after]
      omega

/-- Each internal vertex has degree exactly two. -/
theorem internal_degree (k : ℕ) (hk : 2 ≤ k) (p : ℕ)
    (i : Fin p) (u : Fin (k+1)) (hu0 : 0 < u.val) (huk : u.val < k) :
    (theta k hk p).degree (thread k hk p i u) = 2 := by
  have hne : thread k hk p i (before k hk u) ≠ thread k hk p i (after k hk u huk) := by
    intro h
    have hu := (thread k hk p i).injective h
    have hv := congrArg Fin.val hu
    dsimp [before, after] at hv
    omega
  rw [SimpleGraph.degree, internal_neighborFinset k hk p i u hu0 huk]
  simp [hne]

/-- An endpoint with a unique interior neighbor in the base path has one
neighbor in each thread and therefore degree `p` in the disjoint power. -/
theorem degree_endpoint_of_unique_neighbor (k : ℕ) (hk : 2 ≤ k) (p : ℕ)
    (i : Fin p) (u v : Fin (k+1)) (hu : u.val = 0 ∨ u.val = k)
    (hv0 : 0 < v.val) (hvk : v.val < k)
    (hunique : ∀ w, (SimpleGraph.pathGraph (k+1)).Adj u w ↔ w = v) :
    (theta k hk p).degree (thread k hk p i u) = p := by
  classical
  have hneighbors : (theta k hk p).neighborFinset (thread k hk p i u) =
      (univ : Finset (Fin p)).image (fun j => thread k hk p j v) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨j, a, b, hab, ha, hb⟩ := (theta_adj_iff k hk p _ _).mp hx
      have ha' : a = u := ((thread_eq_iff k hk p j i a u).mp ha).1
      subst a
      have hb' : b = v := (hunique b).mp hab
      subst b
      exact ⟨j, hb⟩
    · rintro ⟨j, rfl⟩
      apply (theta_adj_iff k hk p _ _).mpr
      refine ⟨j, u, v, (hunique v).mpr rfl, ?_, rfl⟩
      exact (thread_eq_iff k hk p j i u u).mpr ⟨rfl, Or.inl hu⟩
  have hinj : Function.Injective (fun j : Fin p => thread k hk p j v) := by
    intro j l h
    have h' := (thread_eq_iff k hk p j l v v).mp h
    rcases h'.2 with hends | hjl
    · omega
    · exact hjl
  rw [SimpleGraph.degree, hneighbors, Finset.card_image_of_injective _ hinj]
  simp

/-- The first terminal has exactly `p` neighbors. -/
theorem firstTerminal_degree (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    (theta k hk p).degree (firstTerminal k hk p hp) = p := by
  let u : Fin (k+1) := ⟨0, by omega⟩
  let v : Fin (k+1) := ⟨1, by omega⟩
  have h : (theta k hk p).degree (thread k hk p ⟨0,hp⟩ u) = p := by
    apply degree_endpoint_of_unique_neighbor k hk p ⟨0,hp⟩ u v
      (Or.inl rfl) (by dsimp [v]; omega) (by dsimp [v]; omega)
    intro w
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · intro hw
      apply Fin.ext
      dsimp [u, v] at hw ⊢
      omega
    · intro hw
      subst w
      dsimp [u, v]
      omega
  exact h

/-- The second terminal also has exactly `p` neighbors. -/
theorem lastTerminal_degree (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    (theta k hk p).degree (lastTerminal k hk p hp) = p := by
  let u : Fin (k+1) := ⟨k, by omega⟩
  let v : Fin (k+1) := ⟨k-1, by omega⟩
  have h : (theta k hk p).degree (thread k hk p ⟨0,hp⟩ u) = p := by
    apply degree_endpoint_of_unique_neighbor k hk p ⟨0,hp⟩ u v
      (Or.inr rfl) (by dsimp [v]; omega) (by dsimp [v]; omega)
    intro w
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · intro hw
      apply Fin.ext
      dsimp [u, v] at hw ⊢
      have := w.isLt
      omega
    · intro hw
      subst w
      dsimp [u, v]
      omega
  exact h

/-- Every nonterminal theta vertex has degree two. -/
theorem degree_eq_two_of_not_terminal (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (x : ThetaVertex k p) (hfirst : x ≠ firstTerminal k hk p hp)
    (hlast : x ≠ lastTerminal k hk p hp) : (theta k hk p).degree x = 2 := by
  obtain ⟨i, u, rfl⟩ := theta_vertices_covered k hk p hp x
  have hu0 : 0 < u.val := by
    by_contra h
    have hzero : u = ⟨0, by omega⟩ := by
      apply Fin.ext
      change u.val = 0
      omega
    apply hfirst
    simp only [hzero, firstTerminal]
    exact thread_first_eq k hk p i ⟨0, hp⟩
  have huk : u.val < k := by
    by_contra h
    have hlastpos : u = ⟨k, by omega⟩ := by
      apply Fin.ext
      change u.val = k
      have := u.isLt
      omega
    apply hlast
    simp only [hlastpos, lastTerminal]
    exact thread_last_eq k hk p i ⟨0, hp⟩
  exact internal_degree k hk p i u hu0 huk

/-- All odd-part vertices except possibly the last terminal have degree two. -/
theorem odd_degree_le_two_except_last (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (x : ThetaVertex k p) (hx : x ∉ evenVertices k hk p)
    (hnotlast : x ≠ lastTerminal k hk p hp) : (theta k hk p).degree x ≤ 2 := by
  have hnotfirst : x ≠ firstTerminal k hk p hp := by
    intro h
    apply hx
    rw [h]
    exact firstTerminal_mem_evenVertices k hk p hp
  rw [degree_eq_two_of_not_terminal k hk p hp x hnotfirst hnotlast]

end E571ThetaFamily
