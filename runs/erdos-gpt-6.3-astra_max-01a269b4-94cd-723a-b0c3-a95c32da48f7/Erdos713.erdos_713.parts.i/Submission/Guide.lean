import Submission.Wings

/-! Walking in either direction through a wing. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {w t : Wing V}

private lemma incB (w : Wing V) : w.b.colors ⊆ w.mid :=
  subset_union_left.trans subset_union_left
private lemma incC (w : Wing V) : w.c.colors ⊆ w.mid :=
  subset_union_right.trans subset_union_left
private lemma incD (w : Wing V) : w.d.colors ⊆ w.mid := subset_union_right
private lemma incM (w : Wing V) : w.mid ⊆ w.seed :=
  subset_union_right.trans (subset_insert ..)
private lemma incA (w : Wing V) : w.a.colors ⊆ w.seed :=
  subset_union_left.trans (subset_insert ..)

namespace Wing.Ok

lemma middle (h : w.Ok F) : Knows F.d (insert (w.a.p 12) w.mid) {w.e.p 0} := by
  let A := insert (w.a.p 12) w.mid
  have hb : Knows F.d A {w.b.p 0} := by rw [h.ab]; exact Knows.mem (mem_insert_self ..)
  have hc : Knows F.d A {w.c.p 0} := by
    rw [h.bc]
    exact h.hb.trace.walk (Nat.zero_le 12) le_rfl hb (Knows.sub ((incB w).trans (subset_insert ..)))
  have hd : Knows F.d A {w.d.p 0} := by
    rw [h.cd]
    exact h.hc.trace.walk (Nat.zero_le 12) le_rfl hc (Knows.sub ((incC w).trans (subset_insert ..)))
  rw [h.de]
  exact h.hd.trace.walk (Nat.zero_le 12) le_rfl hd (Knows.sub ((incD w).trans (subset_insert ..)))

lemma backward (h : w.Ok F) {i : Fin 5} (hi : i ≠ 0) (hi' : i ≠ 4) {n : ℕ} (hn : n ≤ 12) :
    Knows F.d (insert ((w.get i).p n) w.mid) {w.a.p 12} := by
  let A := insert ((w.get i).p n) w.mid
  have goB {j : ℕ} (hj : j ≤ 12) (hb : Knows F.d A {w.b.p j}) : Knows F.d A {w.a.p 12} := by
    rw [←h.ab]
    exact h.hb.trace.walk hj (Nat.zero_le _) hb (Knows.sub ((incB w).trans (subset_insert ..)))
  have goC {j : ℕ} (hj : j ≤ 12) (hc : Knows F.d A {w.c.p j}) : Knows F.d A {w.a.p 12} := by
    apply goB (j:=12) le_rfl
    rw [←h.bc]
    exact h.hc.trace.walk hj (Nat.zero_le _) hc (Knows.sub ((incC w).trans (subset_insert ..)))
  have goD {j : ℕ} (hj : j ≤ 12) (hd : Knows F.d A {w.d.p j}) : Knows F.d A {w.a.p 12} := by
    apply goC (j:=12) le_rfl
    rw [←h.cd]
    exact h.hd.trace.walk hj (Nat.zero_le _) hd (Knows.sub ((incD w).trans (subset_insert ..)))
  have start : Knows F.d A {(w.get i).p n} := Knows.mem (mem_insert_self _ _)
  fin_cases i
  · exact (hi rfl).elim
  · exact goB hn start
  · exact goC hn start
  · exact goD hn start
  · exact (hi' rfl).elim

lemma guided (h : w.Ok F) (i : Fin 5) {n : ℕ} (hn : n ≤ 12) : Knows F.d w.seed {(w.get i).p n} := by
  have h₁ (j) (hj : j ≤ 12) : Knows F.d w.seed {w.a.p j} :=
    (h.ha.trace.path (Nat.zero_le 12)).get F.D (w.a.p_mem hj) |>.up F.D (insert_subset_insert _ subset_union_left)
  have h₂ (j) (hj : j ≤ 12) : Knows F.d w.seed {w.b.p j} := by
    apply h.hb.trace.walk (Nat.zero_le _) hj
    · rw [h.ab]; exact h₁ 12 le_rfl
    · exact Knows.sub ((incB w).trans (incM w))
  have h₃ (j) (hj : j ≤ 12) : Knows F.d w.seed {w.c.p j} := by
    apply h.hc.trace.walk (Nat.zero_le _) hj
    · rw [h.bc]; exact h₂ 12 le_rfl
    · exact Knows.sub ((incC w).trans (incM w))
  have h₄ (j) (hj : j ≤ 12) : Knows F.d w.seed {w.d.p j} := by
    apply h.hd.trace.walk (Nat.zero_le _) hj
    · rw [h.cd]; exact h₃ 12 le_rfl
    · exact Knows.sub ((incD w).trans (incM w))
  have h₅ (j) (hj : j ≤ 12) : Knows F.d w.seed {w.e.p j} := by
    apply h.he.trace.walk (Nat.zero_le _) hj
    · rw [h.de]; exact h₄ 12 le_rfl
    · rw [Stroke.same_colors h.ea]; exact Knows.sub (incA w)
  fin_cases i
  · exact h₁ n hn
  · exact h₂ n hn
  · exact h₃ n hn
  · exact h₄ n hn
  · exact h₅ n hn

end Wing.Ok

namespace Duet

/-- A positive position in the first four strokes of one wing costs a
whole unit even given the seed of the other wing. -/
lemma foreign (h : Duet F w t) {i : Fin 5} (hi : i ≠ 4) {n : ℕ} (hn : n ≤ 12)
    (hp : i = 0 → 0 < n) : F.d (insert ((w.get i).p n) t.seed) = 50 := by
  have D := F.D
  have ha (j : ℕ) (hj : j ≤ 12) (hp : 0 < j) : F.d (insert (w.a.p j) t.seed) = 50 := by
    let A := insert (w.a.p 0) w.a.colors
    have h₁ : F.d (t.seed ∪ A) = 61 := by
      have h₂ := h.flip.gen
      rw [Wing.seed,h.source] at h₂ ⊢
      unfold A
      dcalc [h₂]
    have k : Knows F.d A {w.a.p j} :=
      (h.left.ha.trace.path (Nat.zero_le 12)).get D (w.a.p_mem hj)
    have h₃ := D.bridge (C:={w.a.p 0,w.a.p j}) (A:=insert (w.a.p j) t.seed)
      (B:=insert (w.a.p j) A) (by rw [Wing.seed,h.source]; dsub) (by unfold A; dsub)
    have h₄ : F.d A = 13 := h.left.ha.gen (Nat.zero_le _)
    dcalc [h₁,h₃,h₄,k.eq,h.left.ha.pair (Nat.zero_le 12) hj hp.ne,h.right.gen,
      D.add1 (w.a.p j) t.seed,h.left.ha.unit hj,D.up (t.seed ∪ A) {w.a.p j}]
  by_cases h0 : i = 0
  · subst i; exact ha n hn (hp rfl)
  have hm : w.mid ⊆ t.seed := by rw [←h.mid]; exact incM t
  have hb := (h.left.backward h0 hi hn).up D (insert_subset_insert _ hm)
  dcalc [hb.cost D t.seed,ha 12 le_rfl (by decide),D.add1 ((w.get i).p n) t.seed,
    (h.left.good i).unit hn,h.right.gen]

lemma different (h : Duet F w t) {i j : Fin 5} (hi : i ≠ 4) (n m : Fin 12) :
    (w.get i).p (n.val+1) ≠ (t.get j).p (m.val+1) := by
  intro e
  have hx := h.foreign hi (show n.val+1 ≤ 12 by omega) (by intros; omega)
  rw [e] at hx
  dcalc [hx,(h.right.guided j (show m.val+1 ≤ 12 by omega)).eq,h.right.gen]

lemma shared (h : Duet F w t) {i : Fin 5} (hi : i ≠ 0) (hi' : i ≠ 4) :
    Stroke.Paired F (w.get i) (t.get i) := by
  have D := F.D
  have hs : (t.get i).label = (w.get i).label := by
    fin_cases i
    · exact (hi rfl).elim
    · exact h.sb
    · exact h.sc
    · exact h.sd
    · exact (hi' rfl).elim
  have hm : (w.get i).colors ⊆ t.seed := by
    rw [← Stroke.same_colors hs]
    fin_cases i
    · exact (hi rfl).elim
    · exact (incB t).trans (incM t)
    · exact (incC t).trans (incM t)
    · exact (incD t).trans (incM t)
    · exact (hi' rfl).elim
  have k := ((h.right.guided i (Nat.zero_le 12)).cons D (Knows.sub hm))
  have ha := h.foreign hi' (Nat.zero_le 12) (fun e => (hi e).elim)
  have hall : F.d (t.seed ∪ {(w.get i).p 0}) = F.d t.seed + F.d {(w.get i).p 0} := by
    dcalc [ha,h.right.gen,(h.left.good i).unit (Nat.zero_le 12)]
  refine ⟨h.left.good i,h.right.good i,hs,?_⟩
  have ht := (h.right.good i).gen (Nat.zero_le 12)
  rw [Stroke.same_colors hs] at ht
  dcalc [k.add D hall,ht,(h.left.good i).unit (Nat.zero_le 12)]
end Duet
end EP713
