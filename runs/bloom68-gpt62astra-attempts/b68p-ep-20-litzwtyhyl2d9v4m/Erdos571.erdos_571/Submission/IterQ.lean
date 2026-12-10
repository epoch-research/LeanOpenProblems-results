import Submission.Pattern

/-! Orientation, simplicity, and rigidity of the full two-apex expansion. -/
namespace E571.Iter
open Function SimpleGraph

private def parity (j : ℕ) : Bool := decide (j % 2 = 1)

private lemma parity_succ (j : ℕ) : parity (j+1) = !(parity j) := by
  by_cases h : j % 2 = 1
  · simp [parity, h, show (j+1)%2 ≠ 1 by omega]
  · simp [parity, h, show (j+1)%2 = 1 by omega]

/-- Old originals on side `s` have this new color after replacement by paths of
length `k+1`. In particular all originals have color false if that length is even. -/
def oldColor (k : ℕ) (s : Bool) : Bool := s && parity (k+1)

def qcolor (P : Pattern) (k : ℕ) : P.QV k → Bool
  | .inl s => !(oldColor k s)
  | .inr (.inl v) => oldColor k (P.side v)
  | .inr (.inr (_,j)) => parity (j.val+1)

private lemma color_pos (P : Pattern) (k : ℕ) (e : P.E) (j : ℕ) (hj : j ≤ k+1) :
    qcolor P k (P.pos k e j) = parity j := by
  unfold Pattern.pos; split_ifs with h0 h
  · subst j; simp [qcolor, oldColor, P.src_side, parity]
  · change parity (j-1+1) = _; rw [Nat.sub_add_cancel (by omega)]
  · have : j = k+1 := by omega
    simp [this, qcolor, oldColor, P.dst_side]

lemma qcolors_ne (P : Pattern) (k : ℕ) (a : P.QE k) :
    qcolor P k (P.qfrom k a) ≠ qcolor P k (P.qto k a) := by
  rcases a with v|⟨e,j⟩
  · simp [Pattern.qfrom,Pattern.qto,qcolor]
  · simp only [Pattern.qfrom,Pattern.qto, color_pos _ _ _ _ (Nat.le_of_lt j.isLt),
      color_pos _ _ _ _ j.isLt, parity_succ]
    cases parity j.val <;> decide

lemma qadj (P : Pattern) (k : ℕ) (a : P.QE k) : (P.qgraph k).Adj (P.qfrom k a) (P.qto k a) :=
  ⟨fun h => qcolors_ne P k a (congrArg (qcolor P k) h), Or.inl ⟨a,rfl,rfl⟩⟩

lemma qproper (P : Pattern) (k : ℕ) ⦃x z⦄ (h : (P.qgraph k).Adj x z) :
    qcolor P k x ≠ qcolor P k z := by
  obtain ⟨_,⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩⟩ := (fromRel_adj ..).mp h
  · exact qcolors_ne P k e
  · exact (qcolors_ne P k e).symm

/-- A function constant across edges is constant on the full expansion: the edge `e₀`
joins the two stars through one subdivided path. This also covers isolated old vertices. -/
private lemma qconstant {T : Type} (P : Pattern) (k : ℕ) (e₀ : P.E) (d : P.QV k → T)
    (hd : ∀ a : P.QE k, d (P.qfrom k a) = d (P.qto k a)) : ∀ x, d x = d (.inl false) := by
  have star (v : P.V) : d (.inr (.inl v)) = d (.inl (P.side v)) := (hd (.inl v)).symm
  have path (e : P.E) (j : ℕ) (hj : j ≤ k+1) : d (P.pos k e j) = d (.inl false) := by
    induction j with
    | zero => simpa [Pattern.pos, P.src_side] using star (P.src e)
    | succ j ih =>
      exact (hd (.inr (e,⟨j,by omega⟩))).symm.trans (ih (by omega))
  have endpt : d (.inr (.inl (P.dst e₀))) = d (.inl false) := by
    simpa [Pattern.pos] using path e₀ (k+1) le_rfl
  have apex (s : Bool) : d (.inl s) = d (.inl false) := by
    cases s
    · rfl
    · simpa [P.dst_side] using (star (P.dst e₀)).symm.trans endpt
  rintro (s|v|⟨e,j⟩)
  · exact apex s
  · exact (star v).trans (apex _)
  · simpa [Pattern.pos, show j.val+1 ≤ k by omega] using path e (j.val+1) (by omega)

lemma qrigid (P : Pattern) (k : ℕ) (e₀ : P.E) (c : P.QV k → Bool)
    (hc : ∀ ⦃u v⦄, (P.qgraph k).Adj u v → c u ≠ c v) :
    ∃ h : Bool, ∀ v, c v = (qcolor P k v ^^ h) := by
  let d (v) := c v ^^ qcolor P k v
  have hh (a : P.QE k) : d (P.qfrom k a) = d (P.qto k a) := by
    have h₁ := hc (qadj P k a)
    have h₂ := qcolors_ne P k a
    dsimp only [d]; revert h₁ h₂
    generalize c (P.qfrom k a) = x, c (P.qto k a) = y,
      qcolor P k (P.qfrom k a) = s, qcolor P k (P.qto k a) = t
    cases x <;> cases y <;> cases s <;> cases t <;> decide
  refine ⟨d (.inl false), fun v => ?_⟩
  rw [← qconstant P k e₀ d hh v]
  dsimp [d]; cases c v <;> cases qcolor P k v <;> rfl

/- Before reorientation the segment edges run in strictly increasing position.
Use a level that recovers that position at both old endpoints and at every internal vertex. -/
private def level (P : Pattern) (k : ℕ) : P.QV k → ℕ
  | .inl _ => k+2
  | .inr (.inl v) => if P.side v then k+1 else 0
  | .inr (.inr (_,j)) => j.val+1

private lemma level_pos (P : Pattern) (k : ℕ) (e : P.E) (j : ℕ) (hj : j ≤ k+1) :
    level P k (P.pos k e j) = j := by
  unfold Pattern.pos; split_ifs with h₀ h
  · subst j; simp [level,P.src_side]
  · change j-1+1 = j; omega
  · simp [level,P.dst_side]; omega

private lemma segment_inj (P : Pattern) (k : ℕ) {e g : P.E} {i j : Fin (k+1)}
    (h₁ : P.pos k e i = P.pos k g j) (h₂ : P.pos k e (i+1) = P.pos k g (j+1)) :
    (e,i) = (g,j) := by
  have hi : i = j := by
    apply Fin.ext
    simpa only [level_pos _ _ _ _ i.isLt.le, level_pos _ _ _ _ j.isLt.le] using congrArg (level P k) h₁
  subst j; congr 1
  by_cases hk : k = 0
  · subst k
    have hi : i = 0 := Fin.ext (by simp)
    subst i
    apply P.distinct
    exact Prod.ext (by simpa [Pattern.pos] using h₁) (by simpa [Pattern.pos] using h₂)
  · by_cases h : i.val = 0
    · simpa [Pattern.pos,h,show 1 ≤ k by omega] using h₂
    · simpa [Pattern.pos,h,show i.val ≤ k by omega] using h₁

private lemma qforward_inj (P : Pattern) (k : ℕ) {a b : P.QE k}
    (hf : P.qfrom k a = P.qfrom k b) (ht : P.qto k a = P.qto k b) : a = b := by
  rcases a with v|⟨e,i⟩ <;> rcases b with w|⟨g,j⟩
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj ht))
  · have h := congrArg (level P k) hf
    change k+2 = level P k (P.pos k g j) at h
    rw [level_pos _ _ _ _ j.isLt.le] at h; omega
  · have h := congrArg (level P k) hf
    change level P k (P.pos k e i) = k+2 at h
    rw [level_pos _ _ _ _ i.isLt.le] at h; omega
  · exact congrArg Sum.inr (segment_inj P k hf ht)

private lemma qnot_reverse (P : Pattern) (k : ℕ) {a b : P.QE k}
    (hf : P.qfrom k a = P.qto k b) (ht : P.qto k a = P.qfrom k b) : False := by
  rcases a with v|⟨e,i⟩ <;> rcases b with w|⟨g,j⟩
  · exact Sum.inl_ne_inr hf
  · have h := congrArg (level P k) hf
    change k+2 = level P k (P.pos k g (j+1)) at h
    rw [level_pos _ _ _ _ j.isLt] at h; omega
  · have h := congrArg (level P k) ht
    change level P k (P.pos k e (i+1)) = k+2 at h
    rw [level_pos _ _ _ _ i.isLt] at h; omega
  · have h := congrArg (level P k) hf
    have h' := congrArg (level P k) ht
    simp only [Pattern.qfrom,Pattern.qto,level_pos _ _ _ _ i.isLt.le,
      level_pos _ _ _ _ i.isLt,level_pos _ _ _ _ j.isLt.le,level_pos _ _ _ _ j.isLt] at h h'
    omega

/-- Orient every edge from false to true, including the apex edges. -/
def front (P : Pattern) (k : ℕ) (a : P.QE k) :=
  if qcolor P k (P.qfrom k a) then P.qto k a else P.qfrom k a

def back (P : Pattern) (k : ℕ) (a : P.QE k) :=
  if qcolor P k (P.qfrom k a) then P.qfrom k a else P.qto k a

lemma color_front (P : Pattern) (k : ℕ) (a : P.QE k) : qcolor P k (front P k a) = false := by
  have h := qcolors_ne P k a
  cases h₁ : qcolor P k (P.qfrom k a) <;> cases h₂ : qcolor P k (P.qto k a) <;> simp_all [front]

lemma color_back (P : Pattern) (k : ℕ) (a : P.QE k) : qcolor P k (back P k a) = true := by
  have h := qcolors_ne P k a
  cases h₁ : qcolor P k (P.qfrom k a) <;> cases h₂ : qcolor P k (P.qto k a) <;> simp_all [back]

lemma front_back_inj (P : Pattern) (k : ℕ) : Injective fun a => (front P k a, back P k a) := by
  intro a b hh
  have hf := congrArg Prod.fst hh; have ht := congrArg Prod.snd hh
  cases ha : qcolor P k (P.qfrom k a) <;> cases hb : qcolor P k (P.qfrom k b) <;>
    simp only [front,back,ha,hb,Bool.false_eq_true,if_true,if_false] at hf ht <;>
    first | exact qforward_inj P k hf ht | exact qforward_inj P k ht hf |
            exact (qnot_reverse P k hf ht).elim | exact (qnot_reverse P k ht hf).elim

lemma front_adj_back (P : Pattern) (k : ℕ) (a : P.QE k) : (P.qgraph k).Adj (front P k a) (back P k a) := by
  unfold front back; split_ifs
  · exact (qadj P k a).symm
  · exact qadj P k a

end E571.Iter
