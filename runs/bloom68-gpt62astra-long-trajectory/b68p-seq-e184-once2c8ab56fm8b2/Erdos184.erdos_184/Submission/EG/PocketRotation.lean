import Submission.EG.Traces

/-! # Rotations at the moving end of a path

Words are written with the moving endpoint first. A rotation reverses a nonempty
initial segment, keeping the pivot and everything after it in place. -/

namespace EG.Pocket

/-- Rotate inside `s`, without ever moving its final vertex. -/
inductive Reach (E : Edges) (s : List ℕ) : List ℕ → Prop
  | start : Reach E s s
  | turn {x y : ℕ} {r u : List ℕ} (prev : Reach E s ((x :: r) ++ y :: u))
      (chord : edge x y ∈ E) : Reach E s ((x :: r).reverse ++ y :: u)

variable {E : Edges} {s q t : List ℕ}

theorem Reach.perm (h : Reach E s q) : q.Perm s := by
  induction h with
  | start => rfl
  | @turn x y r u _ _ ih =>
    exact ((List.reverse_perm (x :: r)).append_right (y :: u)).trans ih

/-- The only new link in the chain is the chord from the old tip to the pivot. -/
private theorem turn_chain {R : ℕ → ℕ → Prop} (sym : ∀ {a b}, R a b → R b a)
    {x y : ℕ} {r u : List ℕ} (h : ((x :: r) ++ y :: u).IsChain R) (hxy : R x y) :
    ((x :: r).reverse ++ y :: u).IsChain R := by
  refine List.IsChain.append (List.isChain_reverse.mpr ?_) h.right_of_append ?_
  · exact h.left_of_append.imp fun {_ _} h' => sym h'
  · simpa only [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff,
      forall_eq'] using hxy

theorem Reach.chain_append (h : Reach E s q)
    (hc : (s ++ t).IsChain fun a b => edge a b ∈ E) :
    (q ++ t).IsChain fun a b => edge a b ∈ E := by
  induction h with
  | start => exact hc
  | @turn x y r u _ he ih =>
    rw [List.append_assoc, List.cons_append] at ih ⊢
    exact turn_chain (fun {a b} => by rw [edge_comm a b]; exact id) ih he

/-- The possible first vertices of the rotated words. -/
noncomputable def tips (E : Edges) (s : List ℕ) : Finset ℕ := by
  classical exact s.toFinset.filter fun x => ∃ u, Reach E s (x :: u)

theorem tips_sub : tips E s ⊆ s.toFinset := by
  classical exact Finset.filter_subset ..

theorem tip_iff {x : ℕ} : x ∈ tips E s ↔ ∃ u, Reach E s (x :: u) := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun ⟨u, hu⟩ => ?_⟩
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hu.perm.mem_iff.mp List.mem_cons_self),
    u, hu⟩

private theorem head_tip (h : Reach E s q) (hn : q ≠ []) : q.head hn ∈ tips E s := by
  exact tip_iff.mpr ⟨q.tail, by rwa [List.cons_head_tail]⟩

/-- The old neighbor of the pivot on its tip side is itself a reachable tip. -/
private theorem next_tip {x y : ℕ} {r u : List ℕ} (h : Reach E s ((x :: r) ++ y :: u))
    (he : edge x y ∈ E) : (x :: r).getLast (by simp) ∈ tips E s := by
  have hn : (x :: r).reverse ≠ [] := by simp
  have hh := head_tip (h.turn he) (by simp)
  rwa [List.head_append_of_ne_nil hn, List.head_reverse] at hh

/-- Successor in the initial path, with `x` itself as fallback. -/
private def step (s : List ℕ) (x : ℕ) : ℕ := match s with
  | [] => x
  | a :: l => if a = x then l.headD x else step l x

private theorem step_pair {l u : List ℕ} {a b : ℕ} (hn : a ∉ l) :
    step (l ++ a :: b :: u) a = b := by
  induction l with
  | nil => simp [step]
  | cons z l ih =>
    have hz : z ≠ a := fun he => hn (by simp [he])
    simp only [List.cons_append, step, if_neg hz]
    exact ih (fun h => hn (List.mem_cons_of_mem _ h))

private theorem original_step {p l u : List ℕ} {a b : ℕ} (hn : p.Nodup)
    (he : p = l ++ a :: b :: u) : step p a = b := by
  subst p
  exact step_pair fun h => (List.nodup_append.mp hn).2.2 _ h _ List.mem_cons_self rfl

/-- Tips and their immediate predecessors and successors on the *initial* path. -/
private def box (s : List ℕ) (A : Finset ℕ) : Finset ℕ :=
  (A ∪ A.image (step s)) ∪ A.image (step s.reverse)

private theorem sub_box (s : List ℕ) (A : Finset ℕ) : A ⊆ box s A :=
  Finset.subset_union_left.trans Finset.subset_union_left

private theorem card_box (s : List ℕ) (A : Finset ℕ) : (box s A).card ≤ 3 * A.card := by
  unfold box
  have h₁ := Finset.card_union_le (A ∪ A.image (step s)) (A.image (step s.reverse))
  have h₂ := Finset.card_union_le A (A.image (step s))
  have h₃ : (A.image (step s)).card ≤ A.card := Finset.card_image_le
  have h₄ : (A.image (step s.reverse)).card ≤ A.card := Finset.card_image_le
  omega

private def Safe (A B : Finset ℕ) (a b : ℕ) : Prop := (a ∈ A → b ∈ B) ∧ (b ∈ A → a ∈ B)

private theorem start_safe (hn : s.Nodup) (A : Finset ℕ) : s.IsChain (Safe A (box s A)) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b l u he
  have h₁ := original_step hn he
  have hrev : s.reverse = u.reverse ++ b :: a :: l.reverse := by simp [he, List.append_assoc]
  have h₂ := original_step (List.nodup_reverse.mpr hn) hrev
  constructor
  · intro ha
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, h₁⟩))
  · intro hb
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, h₂⟩)

/-- In every rotated word, any path neighbor of a reachable tip belongs to the
original box. At a turn this need only be checked for the single new link. -/
private theorem reach_safe (hn : s.Nodup) (h : Reach E s q) :
    q.IsChain (Safe (tips E s) (box s (tips E s))) := by
  induction h with
  | start => exact start_safe hn _
  | @turn x y r u prev he ih =>
    have hz := next_tip prev he
    have hzy := ih.rel_getLast_head_of_append (by simp) (by simp)
    have hy := hzy.1 hz
    have hx : x ∈ tips E s := tip_iff.mpr ⟨_, prev⟩
    exact turn_chain (fun h' => h'.symm) ih ⟨fun _ => hy, fun _ => sub_box _ _ hx⟩

/-- Trap the neighbors that lie on the rotated words, at a cost of at most three
vertices per tip. Longest-path maximality will rule out all other neighbors. -/
theorem rotation_box (hn : s.Nodup) :
    ∃ T : Finset ℕ, T ⊆ s.toFinset ∧ tips E s ⊆ T ∧ T.card ≤ 3 * (tips E s).card ∧
      ∀ x ∈ tips E s, ∀ y ∈ s, y ≠ x → edge x y ∈ E → y ∈ T := by
  let A := tips E s
  refine ⟨s.toFinset ∩ box s A, Finset.inter_subset_left, ?_,
    (Finset.card_le_card Finset.inter_subset_right).trans (card_box s A), ?_⟩
  · exact fun _ hx => Finset.mem_inter.mpr ⟨tips_sub hx, sub_box _ _ hx⟩
  · intro x hx y hy hne he
    refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, ?_⟩
    obtain ⟨r, hr⟩ := tip_iff.mp hx
    have hyr := List.mem_cons.mp (hr.perm.mem_iff.mpr hy)
    obtain ⟨b, u, rfl, _⟩ := List.eq_append_cons_of_mem (hyr.resolve_left hne)
    change Reach E s ((x :: b) ++ y :: u) at hr
    have hzy := (reach_safe hn hr).rel_getLast_head_of_append (by simp) (by simp)
    exact hzy.1 (next_tip hr he)

end EG.Pocket
