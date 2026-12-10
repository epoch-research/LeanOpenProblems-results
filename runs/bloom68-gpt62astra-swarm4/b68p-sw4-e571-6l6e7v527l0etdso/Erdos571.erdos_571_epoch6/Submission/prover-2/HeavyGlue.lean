import Submission.HeavyGlueResources
import Submission.ApexDefs

/-! # Gluing rich paths to two terminal brooms

A leg of the target goes through `m` successive rich `h`-hops and then
backwards along one `r`-arm of the right broom. We first describe that leg
entirely in the disjoint-union model `Glue.Role`. Its position map has a left
inverse on the actual target vertices: each private junction, hop interior or
arm vertex remembers both its edge and its position. This also covers `r = 0`,
when the last hop goes directly to the right branch shared by several legs.
-/

open SimpleGraph

namespace Erdos571.Heavy.Glue

variable {V : Type} {G : SimpleGraph V} {X Y : Finset V} {s t m h r : ℕ}

private abbrev K (s t : ℕ) := completeBipartiteGraph (Fin s) (Fin t)
private abbrev Edge (s t : ℕ) := OE (K s t) Sum.isRight

private def edge (e : Pair s t) : Edge s t :=
  ⟨(.inl e.1,.inr e.2), rfl, rfl, .inl ⟨rfl,rfl⟩⟩

private def pair : Edge s t → Pair s t
  | ⟨(.inl a,.inr b), _⟩ => (a,b)
  | ⟨(.inl _,.inl _), hp⟩ => nomatch hp.2.1
  | ⟨(.inr _,_), hp⟩ => nomatch hp.1

private theorem edge_pair (e : Edge s t) : edge (pair e) = e := by
  rcases e with ⟨⟨a|a,b|b⟩,ha,hb,_⟩
  · cases hb
  · rfl
  · cases ha
  · cases ha

/-- In the chain part, quotient and remainder locate the hop and the step in
that hop. In the terminal part we count backwards from the right branch. -/
private def pos (m r : ℕ) (hh : 0 < h) (e : Pair s t) (i : ℕ) : Role s t m h r :=
  if hi : i < m*h then
    onHop e ⟨i/h, (Nat.div_lt_iff_lt_mul hh).mpr hi⟩ ⟨i%h, by have := Nat.mod_lt i hh; omega⟩
  else .inl (right (broomArmNode e.2 e.1 ⟨m*h+r-i, by omega⟩))

private theorem pos_short (hh : 0 < h) (e : Pair s t) (u : Fin m) (k : Fin h) :
    pos m r hh e (u.val*h + k.val) = onHop e u k.castSucc := by
  have hle := Nat.mul_le_mul_right h u.isLt
  rw [Nat.succ_mul] at hle
  have hi : u.val*h+k.val < m*h := by have := k.isLt; omega
  have hq : (u.val*h+k.val)/h = u.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  rw [pos, dif_pos hi]
  exact congrArg₂ (onHop e) (Fin.ext hq) (Fin.ext (Nat.mul_add_mod_of_lt k.isLt))

private theorem pos_multiple (hm : 0 < m) (hh : 0 < h) (e : Pair s t) (u : Fin (m+1)) :
    pos m r hh e (u.val*h) = .inl (junction e u) := by
  by_cases hu : u.val < m
  · let u' : Fin m := ⟨u.val,hu⟩
    let k : Fin h := ⟨0,hh⟩
    calc
      _ = onHop e u' k.castSucc := pos_short hh e u' k
      _ = _ := rfl
  · have he : u = Fin.last m := Fin.ext (by have := u.isLt; dsimp; omega)
    subst u
    simp [pos, junction, hm.ne']; rfl

private theorem pos_hop (hm : 0 < m) (hh : 0 < h) (e : Pair s t) (u : Fin m)
    (k : Fin (h+1)) : pos m r hh e (u.val*h + k.val) = onHop e u k := by
  by_cases hk : k.val < h
  · exact pos_short hh e u ⟨k.val,hk⟩
  · obtain rfl : k = Fin.last h := Fin.ext (by have := k.isLt; dsimp; omega)
    rw [show u.val*h + (Fin.last h).val = u.succ.val*h by exact (Nat.succ_mul _ _).symm]
    rw [pos_multiple hm hh]
    simp [onHop,interp,hh.ne']

private theorem pos_arm (hh : 0 < h) (e : Pair s t) (l : Fin (r+1)) :
    pos m r hh e (m*h+r-l.val) = .inl (right (broomArmNode e.2 e.1 l)) := by
  have hl := l.isLt
  rw [pos, dif_neg (by omega)]
  exact congrArg (fun k => Sum.inl (right (broomArmNode e.2 e.1 k))) (Fin.ext (by dsimp; omega))

private theorem pos_zero (hm : 0 < m) (hh : 0 < h) (e : Pair s t) :
    pos m r hh e 0 = .inl (left (.inr (.inl e.1))) := by
  change pos m r hh e 0 = .inl (junction e (0 : Fin (m+1)))
  simpa only [Fin.val_zero, Nat.zero_mul] using (pos_multiple (r:=r) hm hh e 0)

private theorem pos_last (hh : 0 < h) (e : Pair s t) :
    pos m r hh e (m*h+r) = .inl (right (.inr (.inl e.2))) := by
  change pos m r hh e (m*h+r) = .inl (right (broomArmNode e.2 e.1 (0 : Fin (r+1))))
  simpa only [Fin.val_zero,Nat.sub_zero] using (pos_arm (m:=m) hh e (0 : Fin (r+1)))

/-- Decode resource roles back to target vertices. This makes injectivity
independent of the arithmetic case split used to locate a position. -/
private def traceBase (h : ℕ) : Base s t m r → AV (K s t) Sum.isRight (m*h+r)
  | .inl (.inl (.inl _)) => .inl false
  | .inl (.inl (.inr (.inl a))) => .inr (.inl (.inl a))
  | .inl (.inl (.inr (.inr (_,_,k)))) => k.elim0
  | .inl (.inr (.inl _)) => .inl true
  | .inl (.inr (.inr (.inl b))) => .inr (.inl (.inr b))
  | .inl (.inr (.inr (.inr (b,a,k)))) => along (edge (a,b)) (m*h+r) (m*h+r-(k.val+1))
  | .inr (e,k) => along (edge e) (m*h+r) ((k.val+1)*h)

private def trace : Role s t m h r → AV (K s t) Sum.isRight (m*h+r)
  | .inl n => traceBase h n
  | .inr ((e,u),l) => along (edge e) (m*h+r) (u.val*h + (l.val+1))

private theorem trace_arm (hm : 0 < m) (hh : 0 < h) (e : Pair s t) (k : Fin (r+1)) :
    traceBase (m:=m) h (right (broomArmNode e.2 e.1 k)) = along (edge e) (m*h+r) (m*h+r-k.val) := by
  induction k using Fin.cases with
  | zero =>
    rw [Fin.val_zero, Nat.sub_zero, along_last _ (by positivity)]
    rfl
  | succ k => rfl

private theorem trace_junction (hm : 0 < m) (hh : 0 < h) (e : Pair s t) (u : Fin (m+1)) :
    traceBase (r:=r) h (junction e u) = along (edge e) (m*h+r) (u.val*h) := by
  unfold junction
  split_ifs with h0 he
  · rw [h0, Nat.zero_mul, along_zero]; rfl
  · rw [trace_arm hm hh e (Fin.last r), Fin.val_last, Nat.add_sub_cancel, he]
  · change along _ _ ((u.val-1+1)*h) = along _ _ (u.val*h)
    rw [show u.val-1+1 = u.val by omega]

private theorem trace_hop (hm : 0 < m) (hh : 0 < h) (e : Pair s t) (u : Fin m)
    (k : Fin (h+1)) : trace (r:=r) (onHop e u k) = along (edge e) (m*h+r) (u.val*h+k.val) := by
  unfold onHop interp
  split_ifs with h0 hl
  · change traceBase h _ = _
    rw [trace_junction hm hh, Fin.val_castSucc, h0, Nat.add_zero]
  · change traceBase h _ = _
    rw [trace_junction hm hh, Fin.val_succ, Nat.succ_mul, hl]
  · change along _ _ (u.val*h + (k.val-1+1)) = along _ _ (u.val*h+k.val)
    rw [show k.val-1+1 = k.val by omega]

private theorem trace_pos (hm : 0 < m) (hh : 0 < h) (e : Pair s t) {i : ℕ} (hi : i ≤ m*h+r) :
    trace (pos m r hh e i) = along (edge e) (m*h+r) i := by
  unfold pos
  split_ifs with hchain
  · rw [trace_hop hm hh]; exact congrArg (along (edge e) (m*h+r)) (Nat.div_add_mod' i h)
  · change traceBase h _ = _
    rw [trace_arm hm hh]; exact congrArg (along (edge e) (m*h+r)) (by dsimp; omega)

/-- Encode a target vertex using the two brooms and the chain positions. -/
private def encode (m r : ℕ) (hh : 0 < h) : AV (K s t) Sum.isRight (m*h+r) → Role s t m h r
  | .inl false => .inl (left (.inl ()))
  | .inl true => .inl (right (.inl ()))
  | .inr (.inl (.inl a)) => .inl (left (.inr (.inl a)))
  | .inr (.inl (.inr b)) => .inl (right (.inr (.inl b)))
  | .inr (.inr (e,l)) => pos m r hh (pair e) (l.val+1)

private theorem encode_injective (hm : 0 < m) (hh : 0 < h) :
    Function.Injective (encode (s:=s) (t:=t) m r hh) := by
  apply Function.LeftInverse.injective (g := trace)
  rintro (b | (a|b) | ⟨e,l⟩)
  · cases b <;> rfl
  · rfl
  · rfl
  · have hl := l.isLt
    change trace (pos m r hh (pair e) (l.val+1)) = _
    rw [trace_pos hm hh _ (by omega), edge_pair, along_interior _ (by omega) (by omega)]
    rfl

private theorem encode_along (hm : 0 < m) (hh : 0 < h) (w : Edge s t) {i : ℕ} (hi : i ≤ m*h+r) :
    encode m r hh (along w (m*h+r) i) = pos m r hh (pair w) i := by
  obtain ⟨e,rfl⟩ : ∃ e, edge e = w := ⟨_,edge_pair w⟩
  rcases e with ⟨a,b⟩
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [along_zero,pos_zero hm hh]; rfl
  · rcases hi.eq_or_lt with rfl | hi
    · rw [along_last _ h0,pos_last]; rfl
    · rw [along_interior _ h0 hi]
      change pos m r hh _ (i-1+1) = _
      rw [show i-1+1 = i by omega]

/-- Every step is either inside one rich hop, or is a reversed arm edge. -/
private theorem pos_step {F : Role s t m h r ↪ V} (hm : 0 < m) (hh : 0 < h)
    (B : Broom G Y s t r) (hB : ∀ n, F (.inl (right n)) = B.emb n)
    (step : ∀ (e : Pair s t) (u : Fin m) (k : Fin h),
      G.Adj (F (onHop e u k.castSucc)) (F (onHop e u k.succ)))
    (e : Pair s t) {i : ℕ} (hi : i < m*h+r) :
    G.Adj (F (pos m r hh e i)) (F (pos m r hh e (i+1))) := by
  by_cases hc : i < m*h
  · let u : Fin m := ⟨i/h,(Nat.div_lt_iff_lt_mul hh).mpr hc⟩
    let k : Fin h := ⟨i%h,Nat.mod_lt i hh⟩
    have h0 : u.val*h+k.castSucc.val = i := Nat.div_add_mod' _ _
    have h1 : u.val*h+k.succ.val = i+1 := by rw [← h0]; exact (Nat.add_assoc _ _ _).symm
    rw [← congrArg (pos m r hh e) h0, ← congrArg (pos m r hh e) h1, pos_hop hm hh, pos_hop hm hh]
    exact step e u k
  · let l : Fin r := ⟨m*h+r-(i+1), by omega⟩
    have h0 : m*h+r-l.succ.val = i := by dsimp [l]; omega
    have h1 : m*h+r-l.castSucc.val = i+1 := by dsimp [l]; omega
    rw [← congrArg (pos m r hh e) h0, ← congrArg (pos m r hh e) h1, pos_arm, pos_arm, hB,hB]
    exact (B.arm_adj e.2 e.1 l).symm

end Erdos571.Heavy.Glue

namespace Erdos571.Heavy

open Glue in
/-- A right broom and a disjoint left star in the appropriate parity class,
with sufficiently large rich pools, force the full two-apex subdivision of
`K_{s,t}`. No assumption that the brooms avoid the pools is needed. -/
theorem heavyGlue {V : Type} {G : SimpleGraph V} {X Y : Finset V} {s t m h r R : ℕ}
    (hm : 0 < m) (hh : 0 < h)
    (L : Broom G (if m%2=1 then X else Y) 1 s 0) (B : Broom G Y s t r)
    (sep : Disjoint L.footprint B.footprint) (hXY : Disjoint X Y)
    (hX : gluePool s t m r ≤ X.card) (hY : gluePool s t m r ≤ Y.card)
    (hR : glueBound s t m h r ≤ R) (rich : ∀ x ∈ X, ∀ y ∈ Y, GlueRich G h R x y) :
    apexGraph (completeBipartiteGraph (Fin s) (Fin t)) Sum.isRight (m*h+r) ⊑ G := by
  obtain ⟨F,hL,hB,step⟩ := realize L B sep hXY hX hY hR rich
  let g := (⟨encode m r hh,encode_injective hm hh⟩ : AV (K s t) Sum.isRight (m*h+r) ↪ _).trans F
  refine ⟨apexCopy _ _ _ g ?_ ?_⟩
  · rintro (a|b)
    · change G.Adj (F (.inl (left (.inl ())))) (F (.inl (left (.inr (.inl a)))))
      rw [hL,hL]; exact L.spoke a
    · change G.Adj (F (.inl (right (.inl ())))) (F (.inl (right (.inr (.inl b)))))
      rw [hB,hB]; exact B.spoke b
  · intro e i hi
    change G.Adj (F (encode m r hh (along e (m*h+r) i))) (F (encode m r hh (along e (m*h+r) (i+1))))
    rw [encode_along hm hh _ hi.le, encode_along hm hh _ hi]
    exact pos_step hm hh B hB step _ hi

end Erdos571.Heavy
