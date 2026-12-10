import Submission.Seq
import Submission.TailFan

/-! # Routing paths through a selected tail fan -/

namespace Erdos571.Seq

open Function
variable {V : Type*} {j l : ℕ}

/-- Join two words at their common endpoint, dropping the final position of the first word.
No compatibility is needed to define the word, but the walk lemmas use endpoint equality. -/
def join (p : Word V j) (q : Word V l) : Word V (j + l) := fun u ↦
  if H : u.val < j then p ⟨u.val, by omega⟩
  else q ⟨u.val - j, by have := u.isLt; omega⟩

lemma join_eq_prefix {p : Word V j} {q : Word V l} (h : lst p = fst q)
    (u : Fin (j+l+1)) (hu : u.val ≤ j) : join p q u = p ⟨u.val, by omega⟩ := by
  by_cases hlt : u.val < j
  · simp [join,hlt]
  · have eq : u.val = j := by omega
    simpa [join,hlt,eq,lst,fst,Fin.last] using h.symm

lemma join_eq_suffix (p : Word V j) (q : Word V l)
    (u : Fin (j+l+1)) (hu : j ≤ u.val) : join p q u = q ⟨u.val-j, by have := u.isLt; omega⟩ := by
  simp [join,hu.not_gt]

@[simp] lemma join_first {p : Word V j} {q : Word V l} (h : lst p = fst q) :
    fst (join p q) = fst p := join_eq_prefix h 0 (Nat.zero_le _)

@[simp] lemma join_last (p : Word V j) (q : Word V l) : lst (join p q) = lst q := by
  show join p q (Fin.last _) = _
  rw [join_eq_suffix p q _ (by simp)]
  simp [lst, Fin.last]

lemma Walks.join {G : SimpleGraph V} {p : Word V j} {q : Word V l}
    (hp : Walks G p) (hq : Walks G q) (h : lst p = fst q) : Walks G (join p q) := by
  intro u
  by_cases H : u.val < j
  · rw [join_eq_prefix h _ (by simpa using H.le), join_eq_prefix h _ (by simpa using H)]
    exact hp ⟨u.val, H⟩
  · have hu : j ≤ u.val := Nat.le_of_not_gt H
    rw [join_eq_suffix _ _ _ (by simpa using hu), join_eq_suffix _ _ _ (by simpa using Nat.le_succ_of_le hu)]
    have e : u.val+1-j = (u.val-j)+1 := by omega
    let a : Fin l := ⟨u.val-j, by have := u.isLt; omega⟩
    have eq : (⟨u.succ.val-j, by have := a.isLt; change u.val-j<l at this; simp [e,this]⟩ : Fin (l+1)) = a.succ := Fin.ext e
    exact eq.symm ▸ hq a

lemma Valid.join {G : SimpleGraph V} {p : Word V j} {q : Word V l}
    (hp : Valid G p) (hq : Valid G q) (h : lst p = fst q)
    (hprivate : ∀ (s : Fin (j+1)) (t : Fin (l+1)), s.val < j → p s ≠ q t) :
    Valid G (join p q) := by
  refine ⟨hp.1.join hq.1 h, ?_⟩
  intro x y heq
  by_cases hx : x.val < j <;> by_cases hy : y.val < j
  · rw [join_eq_prefix h x hx.le, join_eq_prefix h y hy.le] at heq
    exact Fin.ext (congrArg (fun i : Fin (j+1) ↦ i.val) (hp.2 heq))
  · rw [join_eq_prefix h x hx.le, join_eq_suffix _ _ y (Nat.le_of_not_gt hy)] at heq
    exact False.elim (hprivate _ _ hx heq)
  · rw [join_eq_prefix h y hy.le, join_eq_suffix _ _ x (Nat.le_of_not_gt hx)] at heq
    exact False.elim (hprivate _ _ hy heq.symm)
  · rw [join_eq_suffix _ _ x (Nat.le_of_not_gt hx), join_eq_suffix _ _ y (Nat.le_of_not_gt hy)] at heq
    have hh := congrArg Fin.val (hq.2 heq)
    apply Fin.ext
    change (x.val-j) = (y.val-j) at hh
    omega

end Erdos571.Seq

namespace Erdos571.Tail
open _root_.Erdos571.Seq Function

lemma Node.path_injective {h t l : ℕ} (i : Fin t) (r : Fin h) :
    Injective (Node.path (l := l) i r) := by
  intro x y hxy
  apply Fin.ext
  have := congrArg depth hxy
  simpa using this

lemma Node.path_of_pos {h t l : ℕ} (i : Fin t) (r : Fin h) (z : Fin (l+1)) (hz : 0 < z.val) :
    ∃ s : Fin l, Node.path i r z = .seg i r s := by
  cases z using Fin.cases with
  | zero => exact False.elim (Nat.lt_irrefl 0 hz)
  | succ s => exact ⟨s,rfl⟩

/-- If a family of privately routed prefixes joins the left branch points to the
terminals of a fan, following the fan arms backwards gives mutually private routes to
the right branch points. -/
theorem exists_glued_routes {V : Type*} {j l t h : ℕ} (G : SimpleGraph V)
    (v : V) (a : Fin h ↪ V) (f : Node t h l ↪ V) (hv : ∀ u, f u ≠ v)
    (haf : ∀ r u, a r ≠ f u)
    (hfan : ∀ i r (k : Fin l), G.Adj (f (Node.path i r k.castSucc)) (f (Node.path i r k.succ)))
    (p : (Fin h × Fin t) → Word V j)
    (hval : ∀ c, Valid G (p c)) (hfst : ∀ c, fst (p c) = a c.1)
    (hlst : ∀ c, lst (p c) = f (Node.path c.2 c.1 (Fin.last l)))
    (hfree : ∀ c (s : Fin (j+1)), 0 < s.val → s.val < j →
      p c s ≠ v ∧ (∀ r, p c s ≠ a r) ∧ (∀ z, p c s ≠ f z))
    (hsep : ∀ c d, c ≠ d → ∀ s s', 0 < s.val → s.val < j →
      0 < s'.val → s'.val < j → p c s ≠ p d s') :
    ∃ g : (Fin h × Fin t) → Word V (j+l),
      (∀ c, Valid G (g c) ∧ fst (g c) = a c.1 ∧ lst (g c) = f (.base c.2)) ∧
      (∀ c (s : Fin (j+l+1)), 0 < s.val → s.val < j+l →
        g c s ≠ v ∧ g c s ≠ f .root ∧ (∀ r, g c s ≠ a r) ∧ (∀ i, g c s ≠ f (.base i))) ∧
      (∀ c d, c ≠ d → ∀ s s', 0 < s.val → s.val < j+l →
        0 < s'.val → s'.val < j+l → g c s ≠ g d s') := by
  let q (c : Fin h × Fin t) : Word V l := reverse (fun z ↦ f (Node.path c.2 c.1 z))
  have hfq (c) : Valid G (q c) :=
    Valid.reverse ⟨hfan c.2 c.1, f.injective.comp (Node.path_injective c.2 c.1)⟩
  have hqfirst (c) : fst (q c) = lst (p c) := by
    simpa [q,lst] using (hlst c).symm
  have hqlast (c) : lst (q c) = f (.base c.2) := by simp [q,fst]
  let g (c : Fin h × Fin t) : Word V (j+l) := join (p c) (q c)
  have hcases (c : Fin h × Fin t) (s : Fin (j+l+1)) (hlo : 0 < s.val) (hhi : s.val < j+l) :
      (∃ u : Fin (j+1), 0 < u.val ∧ u.val < j ∧ g c s = p c u) ∨
        ∃ b : Fin l, g c s = f (.seg c.2 c.1 b) := by
    by_cases h : s.val < j
    · exact Or.inl ⟨⟨s.val,by omega⟩,hlo,h,join_eq_prefix (hqfirst c).symm s h.le⟩
    · right
      let z : Fin (l+1) := ⟨s.val-j,by omega⟩
      have hz : 0 < z.rev.val := by simp [z,Fin.val_rev]; omega
      obtain ⟨b, hb⟩ := Node.path_of_pos c.2 c.1 z.rev hz
      refine ⟨b, (join_eq_suffix _ _ s (Nat.le_of_not_gt h)).trans ?_⟩
      exact congrArg f hb
  refine ⟨g, fun c ↦ ?_, fun c s slo shi ↦ ?_, fun c d hcd s s' slo shi tlo thi ↦ ?_⟩
  · refine ⟨(hval c).join (hfq c) (hqfirst c).symm ?_,
      (join_first (hqfirst c).symm).trans (hfst c), (join_last ..).trans (hqlast c)⟩
    intro s z hsj
    change p c s ≠ f (Node.path c.2 c.1 z.rev)
    rcases s.val.eq_zero_or_pos with hs | hs
    · have eq : s = 0 := Fin.ext hs
      rw [eq, show p c 0 = a c.1 from hfst c]
      exact haf _ _
    · exact (hfree c s hs hsj).2.2 _
  · rcases hcases c s slo shi with ⟨u,hlo,hhi,hc⟩ | ⟨b,hc⟩ <;> rw [hc]
    · obtain ⟨hv',ha',hf'⟩ := hfree c u hlo hhi
      exact ⟨hv',hf' _,ha',fun i ↦ hf' _⟩
    · refine ⟨hv _, ?_, fun r ↦ (haf r _).symm, ?_⟩
      · intro e; cases f.injective e
      · intro i e; cases f.injective e
  · rcases hcases c s slo shi with ⟨u,hu,hu',hc⟩ | ⟨b,hc⟩ <;>
      rcases hcases d s' tlo thi with ⟨u',hh,hh',hd⟩ | ⟨b',hd⟩ <;> rw [hc,hd]
    · exact hsep c d hcd u u' hu hu' hh hh'
    · exact (hfree c u hu hu').2.2 _
    · exact ((hfree d u' hh hh').2.2 _).symm
    · intro heq
      obtain ⟨h₂,h₁,_⟩ := Node.seg.inj (f.injective heq)
      exact hcd (Prod.ext h₁ h₂)

end Erdos571.Tail
