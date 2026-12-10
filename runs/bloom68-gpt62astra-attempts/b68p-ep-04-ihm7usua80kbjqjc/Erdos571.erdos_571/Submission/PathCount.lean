import Submission.PathBasic

/-! Upper and lower counts for oriented paths. In particular we can fix any nonempty
set of positions and pay one maximum-degree factor per remaining position. -/
namespace E571.StringPath
open Finset
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k D : ℕ}

open scoped Classical in
/-- Count by encoding each free vertex as a neighbor of the vertex one step closer
(in index distance) to an arbitrary fixed position. -/
theorem count_pins (P : Finset (StringPath V k)) (hP : ∀ p ∈ P, Edges G p)
    (hD : 0 < D) (hdeg : ∀ v, G.degree v ≤ D) (A : Finset (Fin (k+1))) (hA : A.Nonempty)
    (w : StringPath V k) (hw : ∀ p ∈ P, ∀ i ∈ A, p i = w i) :
    P.card ≤ D ^ ((k+1)-A.card) := by
  obtain ⟨r, hr⟩ := hA
  let closer (i : Fin (k+1)) : Fin (k+1) := if h : i < r then ⟨i+1, by omega⟩ else ⟨i-1, by omega⟩
  have hadj (p) (hp : p ∈ P) (i : Fin (k+1)) (hi : i ≠ r) : G.Adj (p (closer i)) (p i) := by
    by_cases h : i < r
    · rw [show closer i = (⟨i,by omega⟩ : Fin k).succ by simp [closer, h]]
      exact (hP p hp ⟨i,by omega⟩).symm
    · have he : i.val - 1 + 1 = i.val := by omega
      let b : Fin k := ⟨i-1, by omega⟩
      have h₁ : closer i = b.castSucc := by simp only [closer, dif_neg h]; rfl
      have h₂ : b.succ = i := Fin.ext he
      rw [h₁, ← h₂]; exact hP p hp b
  have hc v : Fintype.card (G.neighborFinset v) ≤ Fintype.card (Fin D) := by rw [Fintype.card_coe, Fintype.card_fin]; exact hdeg v
  let enc v : G.neighborFinset v ↪ Fin D := (Function.Embedding.nonempty_of_card_le (hc v)).some
  let code (v u : V) : Fin D := if h : u ∈ G.neighborFinset v then enc v ⟨u,h⟩ else ⟨0, hD⟩
  have hcode {v u u' : V} (h : G.Adj v u) (h' : G.Adj v u') (he : code v u = code v u') : u = u' := by
    simp only [code, (G.mem_neighborFinset v u).2 h, (G.mem_neighborFinset v u').2 h', dite_true] at he
    exact congrArg Subtype.val ((enc v).injective he)
  let key (p : StringPath V k) (i : ↥Aᶜ) := code (p (closer i)) (p i)
  have hin : Set.InjOn key P := by
    intro p hp q hq e; funext i
    suffices H : ∀ t, ∀ i : Fin (k+1), i.val - r.val + (r.val - i.val) = t → p i = q i by exact H _ i rfl
    intro t; induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i hi
      by_cases h : i ∈ A
      · exact (hw p hp i h).trans (hw q hq i h).symm
      have hir : i ≠ r := by rintro rfl; contradiction
      have hlt : (closer i).val - r.val + (r.val - (closer i).val) < t := by
        dsimp [closer]; split <;> dsimp <;> omega
      have hpar := ih _ hlt (closer i) rfl
      have hkey := congrFun e ⟨i, mem_compl.2 h⟩
      change code (p (closer i)) (p i) = code (q (closer i)) (q i) at hkey
      rw [← hpar] at hkey
      exact hcode (hadj p hp i hir) (hpar ▸ hadj q hq i hir) hkey
  exact (card_le_card_of_injOn (t := univ) key (fun _ _ => mem_univ _) hin).trans_eq (by simp)

open scoped Classical in
/-- Fix a contiguous subpath. -/
theorem count_piece (P : Finset (StringPath V k)) (hP : ∀ p ∈ P, Edges G p)
    (hD : 0 < D) (hdeg : ∀ v, G.degree v ≤ D) (a j : ℕ) (h : a+j ≤ k)
    (q : StringPath V j) (hq : ∀ p ∈ P, piece p a j h = q) : P.card ≤ D ^ (k-j) := by
  let inc (i : Fin (j+1)) : Fin (k+1) := ⟨a+i,by omega⟩
  have hin : Function.Injective inc := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  let A := univ.image inc
  by_cases hp : P.Nonempty
  · obtain ⟨w, hw⟩ := hp
    have := count_pins P hP hD hdeg A (univ_nonempty.image inc) w (by
      intro p hp i hi; obtain ⟨i,-,rfl⟩ := mem_image.1 hi
      exact congrFun ((hq p hp).trans (hq w hw).symm) i)
    simpa [A, card_image_of_injective _ hin] using this
  · simp [not_nonempty_iff_eq_empty.1 hp]

open scoped Classical in
/-- Simple path population in a graph of sufficiently large minimum degree. -/
theorem count_simple (k d : ℕ) (hmin : ∀ v, d+k ≤ G.degree v) :
    Fintype.card V * d^k ≤ (univ.filter (fun p : StringPath V k => Edges G p ∧ Function.Injective p)).card := by
  induction k with
  | zero =>
    let f (v : V) := fun _ : Fin 1 => v
    simpa using card_le_card_of_injOn (s := univ) (t := univ.filter
      (fun p : StringPath V 0 => Edges G p ∧ Function.Injective p)) f
      (fun v _ => mem_filter.2 ⟨mem_univ _, (fun i => Fin.elim0 i), fun a b _ => Fin.ext (by omega)⟩)
      (fun _ _ _ _ h => congrFun h 0)
  | succ k ih =>
    let s := univ.filter (fun p : StringPath V k => Edges G p ∧ Function.Injective p)
    let t := univ.filter (fun p : StringPath V (k+1) => Edges G p ∧ Function.Injective p)
    have h (p : StringPath V k) (hp : p ∈ s) : d ≤ (t.filter (fun q => Fin.tail q = p)).card := by
      let X := G.neighborFinset (first p) \ verts p
      have hd := hmin (first p); rw [← G.card_neighborFinset_eq_degree] at hd
      have hx : d ≤ X.card := (by omega : d ≤ (G.neighborFinset (first p)).card - (k+1)) |>.trans
        ((Nat.sub_le_sub_left (card_verts_le p) _).trans (le_card_sdiff ..))
      apply hx.trans (card_le_card_of_injOn (fun x : V => Fin.cons x p) ?_ ?_)
      · intro x hx; obtain ⟨h₁,h₂⟩ := mem_sdiff.1 hx; obtain ⟨hep, hip⟩ := (mem_filter.1 hp).2
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, Fin.tail_cons ..⟩
        · intro i; refine Fin.cases ?_ (fun j => ?_) i
          · change G.Adj (Fin.cons (α := fun _ => V) x p 0) (Fin.cons (α := fun _ => V) x p (0 : Fin (k+1)).succ)
            simpa only [Fin.cons_zero, Fin.cons_succ, first] using ((G.mem_neighborFinset _ _).1 h₁).symm
          · change G.Adj (Fin.cons (α := fun _ => V) x p j.castSucc.succ) (Fin.cons (α := fun _ => V) x p j.succ.succ)
            simpa only [Fin.cons_succ] using hep j
        · intro i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
          · simp
          · intro e; exact (h₂ (mem_verts.2 ⟨j, by simpa using e.symm⟩)).elim
          · intro e; exact (h₂ (mem_verts.2 ⟨i, by simpa using e⟩)).elim
          · simpa using fun e => congrArg Fin.succ (hip e)
      · intro x _ y _ e; simpa using congrFun e 0
    have hsum := sum_le_sum h
    have hf := sum_card_fiberwise_eq_card_filter t s (fun q => Fin.tail q)
    rw [hf, sum_const, smul_eq_mul] at hsum
    have hlow : Fintype.card V * d^(k+1) ≤ s.card * d := by
      simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right d (ih (fun v => by have := hmin v; omega))
    exact hlow.trans (hsum.trans (card_filter_le ..))

end E571.StringPath
