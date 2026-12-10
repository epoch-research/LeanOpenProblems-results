import FormalConjecturesUtil

/-! # Counting extensions of a fixed subpath in a finite graph -/

namespace Erdos571.PathCount
open SimpleGraph
open scoped Classical

variable {V : Type*} {m : ℕ}

/-- Predicate for a walk with `m` edges, represented by an ordered tuple of vertices. -/
def IsWalk (G : SimpleGraph V) (p : Fin (m + 1) → V) : Prop :=
  ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)

/-- Consecutive segment with `j` edges starting at position `s` of a walk. -/
def slice (p : Fin (m + 1) → V) (s j : ℕ) (h : s + j ≤ m) : Fin (j + 1) → V :=
  fun i ↦ p ⟨s + i.val, by omega⟩

private theorem boundSeg {m s j : ℕ} (h : s+j ≤ m) (i : Fin (j+1)) : s+i.val < m+1 := by omega
private theorem boundPre {m s j : ℕ} (h : s+j ≤ m) (t : Fin (s+1)) : t.val < m+1 := by omega
private theorem boundPost {m s j : ℕ} (h : s+j ≤ m) (t : Fin (m-(s+j)+1)) : s+j+t.val < m+1 := by omega

/-- A family of walks whose indicated segment takes at most `B.card` distinct values
has at most `B.card * D^(m-j)` elements in a graph with maximum degree `D`. -/
theorem card_le_of_slice [Fintype V] (G : SimpleGraph V) {m s j D : ℕ}
    (h : s + j ≤ m) (hD : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (m + 1) → V)) (B : Finset (Fin (j + 1) → V))
    (hP : ∀ p ∈ P, IsWalk G p) (hB : ∀ p ∈ P, slice p s j h ∈ B) :
    P.card ≤ B.card * D ^ (m-j) := by
  classical
  let c (v : V) : G.neighborSet v ↪ Fin D :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
      simpa only [G.card_neighborSet_eq_degree] using hD v))
  let code (v w : V) (ha : G.Adj v w) : Fin D := c v ⟨w, ha⟩
  have hcode {u v w₁ w₂ : V} (ha : G.Adj u w₁) (hb : G.Adj v w₂) (huv : u = v)
      (he : code u w₁ ha = code v w₂ hb) : w₁ = w₂ := by
    subst v
    exact congrArg Subtype.val ((c u).injective he)
  -- Encode prefix edges towards the left and suffix edges towards the right.
  let pre (p : P) (i : Fin s) := code (p.val ⟨i.val+1, by omega⟩) (p.val ⟨i.val, by omega⟩)
      ((hP p.val p.property ⟨i.val, by omega⟩).symm)
  let post (p : P) (i : Fin (m-(s+j))) :=
    code (p.val ⟨s+j+i.val,by omega⟩) (p.val ⟨s+j+i.val+1,by omega⟩)
      (hP p.val p.property ⟨s+j+i.val,by omega⟩)
  let enc (p : P) : B × ((Fin s → Fin D) × (Fin (m-(s+j)) → Fin D)) :=
    (⟨slice p.val s j h, hB p.val p.property⟩, pre p, post p)
  have inj : Function.Injective enc := by
    intro p q he
    have hs : slice p.val s j h = slice q.val s j h := congrArg (fun z ↦ z.1.val) he
    have hl (i : Fin s) : pre p i = pre q i := congrArg (fun z ↦ z.2.1 i) he
    have hr (i : Fin (m-(s+j))) : post p i = post q i := congrArg (fun z ↦ z.2.2 i) he
    have hs' (i : Fin (j+1)) : p.val ⟨s+i.val,boundSeg h i⟩ = q.val ⟨s+i.val,boundSeg h i⟩ :=
      congrFun hs i
    have hpre (t : Fin (s+1)) : p.val ⟨t.val,boundPre h t⟩ = q.val ⟨t.val,boundPre h t⟩ := by
      induction t using Fin.reverseInduction with
      | last => simpa using hs' 0
      | cast i ih => exact hcode _ _ ih (hl i)
    have hpost (t : Fin (m-(s+j)+1)) :
        p.val ⟨s+j+t.val,boundPost h t⟩ = q.val ⟨s+j+t.val,boundPost h t⟩ := by
      induction t using Fin.induction with
      | zero => simpa using hs' (Fin.last j)
      | succ i ih =>
        have hh := hcode _ _ ih (hr i)
        simpa [Fin.val_succ, Nat.add_assoc] using hh
    apply Subtype.ext
    funext t
    by_cases h₁ : t.val < s
    · exact hpre ⟨t.val,by omega⟩
    by_cases h₂ : t.val ≤ s+j
    · have hh := hs' ⟨t.val-s,by omega⟩
      have hhx : s + (t.val - s) = t.val := by omega
      simpa [hhx] using hh
    · have hh := hpost ⟨t.val-(s+j),by omega⟩
      have hhx : s+j + (t.val - (s+j)) = t.val := by omega
      simpa [hhx] using hh
  have hcard := Fintype.card_le_of_injective enc inj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← Nat.pow_add, show s + (m-(s+j)) = m-j by omega] using hcard

/-- Slices of walks are walks. -/
theorem IsWalk.slice {G : SimpleGraph V} {p : Fin (m + 1) → V} (hp : IsWalk G p)
    (s j : ℕ) (h : s+j ≤ m) : IsWalk G (PathCount.slice p s j h) := by
  intro i
  have hh := hp ⟨s+i.val,by omega⟩
  simpa [PathCount.slice, Fin.val_succ, Nat.add_assoc] using hh

/-- A slice of an injective tuple is injective. -/
theorem slice_injective {p : Fin (m+1) → V} (hp : Function.Injective p)
    (s j : ℕ) (h : s+j ≤ m) : Function.Injective (slice p s j h) := by
  intro a b he
  exact Fin.ext <| Nat.add_left_cancel <| congrArg Fin.val (hp he)

@[simp] theorem slice_slice (p : Fin (m+1) → V) (s j t i : ℕ) (h : s+j ≤ m) (h' : t+i ≤ j) :
    slice (slice p s j h) t i h' = slice p (s+t) i (by omega) := by
  funext a
  simp [slice, Nat.add_assoc]

/-- Number of walks in a family with common starting vertex. -/
theorem card_le_of_init [Fintype V] (G : SimpleGraph V) {m D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (v : V) (P : Finset (Fin (m+1) → V)) (hP : ∀ p ∈ P, IsWalk G p)
    (h0 : ∀ p ∈ P, p 0 = v) : P.card ≤ D^m := by
  let B : Finset (Fin 1 → V) := {fun _ ↦ v}
  have hh := card_le_of_slice G (s := 0) (j := 0) (m := m) (by simp) hD P B hP
  have hh' : ∀ p ∈ P, slice p 0 0 (by simp) ∈ B := by
    intro p hp
    apply Finset.mem_singleton.mpr
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    subst i
    exact h0 p hp
  simpa [B] using hh hh'

/-- Endpoints reachable from `v` by a walk of exactly `m` edges. -/
noncomputable def reach [Fintype V] (G : SimpleGraph V) (v : V) (m : ℕ) : Finset V :=
  Finset.univ.filter fun w ↦ ∃ p : Fin (m+1) → V, IsWalk G p ∧ p 0 = v ∧ p (Fin.last m) = w

@[simp] theorem mem_reach [Fintype V] {G : SimpleGraph V} {v w : V} {m : ℕ} :
    w ∈ reach G v m ↔ ∃ p : Fin (m+1) → V, IsWalk G p ∧ p 0 = v ∧ p (Fin.last m) = w := by
  simp [reach]

theorem card_reach_le [Fintype V] (G : SimpleGraph V) {m D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (v : V) : (reach G v m).card ≤ D^m := by
  classical
  let P : Finset (Fin (m+1) → V) := Finset.univ.filter (fun p ↦ IsWalk G p ∧ p 0 = v)
  have hP : ∀ p ∈ P, IsWalk G p ∧ p 0 = v := by simp [P]
  have hR : reach G v m ⊆ P.image (fun p ↦ p (Fin.last m)) := by
    intro w hw
    rcases mem_reach.mp hw with ⟨p,hp,h0,hl⟩
    exact Finset.mem_image.mpr ⟨p,by simp [P,hp,h0],hl⟩
  exact (Finset.card_le_card hR).trans <| Finset.card_image_le.trans <|
    card_le_of_init G hD v P (fun p hp ↦ (hP p hp).1) (fun p hp ↦ (hP p hp).2)

end Erdos571.PathCount
