import Submission.HeavyDefs

/-! Concatenation of rows which meet only at the junction. -/

namespace Erdos571.Lift

open Finset

namespace RowJoin

variable {V : Type} {G : SimpleGraph V} {s i : ℕ}

theorem mem_verts (p : Row V s) (a : Fin (s+1)) : p a ∈ p.verts := by
  classical exact mem_image_of_mem p (mem_univ a)

theorem mem_inner (p : Row V s) (a : Fin (s+1)) (h₀ : 0 < a.val) (h₁ : a.val < s) :
    p a ∈ p.inner := by
  classical exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _, h₀, h₁⟩)

theorem verts_cases {p : Row V s} {v : V} (hv : v ∈ p.verts) :
    v = p.first ∨ v = p.last ∨ v ∈ p.inner := by
  classical
  obtain ⟨a, _, rfl⟩ := mem_image.mp hv
  by_cases h₀ : a.val = 0
  · exact Or.inl (congrArg p (Fin.ext h₀))
  by_cases h₁ : a.val = s
  · exact Or.inr (Or.inl (congrArg p (Fin.ext h₁)))
  exact Or.inr (Or.inr (mem_inner p a (by omega) (by omega)))

def reverse (p : Row V s) : Row V s := fun a => p a.rev

@[simp] theorem reverse_first (p : Row V s) : (reverse p).first = p.last := by
  simp [reverse, Row.first, Row.last]

@[simp] theorem reverse_last (p : Row V s) : (reverse p).last = p.first := by
  simp [reverse, Row.first, Row.last]

theorem reverse_path {p : Row V s} (hp : Row.isPath G p) : Row.isPath G (reverse p) := by
  refine ⟨fun a => ?_, hp.2.comp Fin.rev_injective⟩
  simpa only [reverse, Fin.rev_castSucc, Fin.rev_succ] using (hp.1 a.rev).symm

theorem reverse_verts_subset (p : Row V s) : (reverse p).verts ⊆ p.verts := by
  classical
  intro v hv
  obtain ⟨a, _, rfl⟩ := mem_image.mp hv
  exact mem_verts p a.rev

theorem reverse_inner_subset (p : Row V s) : (reverse p).inner ⊆ p.inner := by
  classical
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  obtain ⟨_, h₀, h₁⟩ := mem_filter.mp ha
  have := Fin.add_rev_cast a
  exact mem_inner p a.rev (by omega) (by omega)

/-- The entries strictly before the last. In particular `before` is empty at length zero. -/
noncomputable def before (q : Row V i) : Finset V := by
  classical exact univ.image (fun a : Fin i => q a.castSucc)

theorem before_cases {q : Row V i} {v : V} (hv : v ∈ before q) :
    v = q.first ∨ v ∈ q.inner := by
  classical
  obtain ⟨a, _, rfl⟩ := mem_image.mp hv
  by_cases ha : a.val = 0
  · exact Or.inl (congrArg q (Fin.ext ha))
  exact Or.inr (mem_inner q a.castSucc (Nat.pos_of_ne_zero ha) a.isLt)

theorem before_reverse_subset_after (q : Row V i) : before (reverse q) ⊆ q.after := by
  classical
  intro v hv
  obtain ⟨a, _, rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨a.rev, mem_univ _, by simp [reverse, Fin.rev_castSucc]⟩

open Classical in
/-- Append two paths at their common endpoint. The only suffix vertices that can
be internal to the result are those strictly before the end of the suffix. -/
theorem append_at (p : Row V s) (q : Row V i) (hp : Row.isPath G p) (hq : Row.isPath G q)
    (he : p.last = q.first)
    (hcommon : ∀ {v}, v ∈ p.verts → v ∈ q.verts → v = p.last) :
    ∃ f : Row V (s+i), Row.isPath G f ∧ f.first = p.first ∧ f.last = q.last ∧
      f.inner ⊆ p.inner ∪ before q := by
  classical
  let f : Row V (s+i) := Fin.append (m := s) (n := i+1) (fun a : Fin s => p a.castSucc) q
  have right (a : Fin (s+i+1)) (ha : s ≤ a.val) :
      f a = q ⟨a.val-s, by omega⟩ := by
    let b : Fin (i+1) := ⟨a.val-s, by omega⟩
    have e : a = Fin.natAdd s b := Fin.ext (by change a.val = s+(a.val-s); omega)
    exact (congrArg f e).trans (Fin.append_right (fun k : Fin s => p k.castSucc) q b)
  have left (a : Fin (s+i+1)) (ha : a.val ≤ s) :
      f a = p ⟨a.val, by omega⟩ := by
    obtain h | h := lt_or_eq_of_le ha
    · let b : Fin s := ⟨a.val, h⟩
      have e : a = Fin.castAdd (i+1) b := Fin.ext rfl
      exact (congrArg f e).trans (Fin.append_left (fun k : Fin s => p k.castSucc) q b)
    · calc
        f a = q ⟨a.val-s, by omega⟩ := right a h.ge
        _ = q.first := congrArg q (Fin.ext (by change a.val-s = 0; omega))
        _ = p.last := he.symm
        _ = _ := congrArg p (show Fin.last s = (⟨a.val, by omega⟩ : Fin (s+1)) from Fin.ext h.symm)
  refine ⟨f, ⟨?_, ?_⟩, left 0 (Nat.zero_le _), ?_, ?_⟩
  · intro a
    by_cases ha : a.val < s
    · rw [left a.castSucc ha.le, left a.succ ha]
      exact hp.1 ⟨a.val, ha⟩
    · have h : s ≤ a.val := Nat.le_of_not_gt ha
      rw [right a.castSucc h, right a.succ (h.trans (Nat.le_succ _))]
      let b : Fin i := ⟨a.val-s, by omega⟩
      have e : (⟨a.succ.val-s, by change (a.val+1)-s < i+1; omega⟩ : Fin (i+1)) = b.succ :=
        Fin.ext (by change (a.val+1)-s = (a.val-s)+1; omega)
      rw [e]
      exact hq.1 b
  · apply Fin.append_injective_iff.mpr
    refine ⟨fun _ _ hab => Fin.castSucc_inj.mp (hp.2 hab), hq.2, ?_⟩
    intro a b hab
    have eq := hcommon (mem_verts p a.castSucc) (hab ▸ mem_verts q b)
    exact a.isLt.ne (congrArg Fin.val (hp.2 eq))
  · calc
      f.last = q ⟨(s+i)-s, by omega⟩ := right (Fin.last _) (Nat.le_add_right _ _)
      _ = q.last := congrArg q (Fin.ext (by change s+i-s = i; omega))
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨_, h₀, h₁⟩ := mem_filter.mp ha
    by_cases h : a.val < s
    · apply mem_union_left
      rw [left a h.le]
      exact mem_inner p _ h₀ h
    · apply mem_union_right
      rw [right a (Nat.le_of_not_gt h)]
      let b : Fin i := ⟨a.val-s, by omega⟩
      exact mem_image_of_mem (fun k : Fin i => q k.castSucc) (mem_univ b)

end RowJoin

open Classical in
/-- Join a path ending at the tip of a fan arm to that arm traversed backwards. -/
theorem join_arm {V : Type} {G : SimpleGraph V} {s i : ℕ} (p : Row V s) (q : Row V i)
    (hp : Row.isPath G p) (hq : Row.isPath G q) (he : p.last = q.last)
    (havoid : Disjoint p.inner q.verts) (hleft : p.first ∉ q.verts) :
    ∃ f : Row V (s+i), Row.isPath G f ∧ f.first = p.first ∧ f.last = q.first ∧
      f.inner ⊆ p.inner ∪ q.after := by
  classical
  obtain ⟨f, hf, h₀, h₁, hi⟩ := RowJoin.append_at p (RowJoin.reverse q) hp
    (RowJoin.reverse_path hq) (he.trans (RowJoin.reverse_first q).symm) (by
      intro v hv hw
      have hqv := RowJoin.reverse_verts_subset q hw
      rcases RowJoin.verts_cases hv with eq | eq | hinner
      · exact (hleft (eq ▸ hqv)).elim
      · exact eq
      · exact (disjoint_left.mp havoid hinner hqv).elim)
  exact ⟨f, hf, h₀, h₁.trans (RowJoin.reverse_last q),
    hi.trans (union_subset_union_right (RowJoin.before_reverse_subset_after q))⟩

end Erdos571.Lift
