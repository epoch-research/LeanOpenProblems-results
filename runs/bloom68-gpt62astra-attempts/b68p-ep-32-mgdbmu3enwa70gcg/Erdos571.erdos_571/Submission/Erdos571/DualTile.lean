import Submission.Erdos571.DualTileFrame
import Submission.Erdos571.ActiveRoots

/-! The private-only direct-pole tile. `s` new private roles are allocated
per old edge. Only colors used by old private roles get a new shared root. -/
namespace E571Work.Tile
open Function E571Work.Dual
noncomputable section
namespace Split
variable {a c r : ℕ} (P : Tile a c r) (s : ℕ)

abbrev A (a c s : ℕ) := a + s*(a+c)
abbrev Priv (a c s : ℕ) := Fin a ⊕ Fin (a+c) × Fin s
abbrev Edge (a c s : ℕ) := Fin a ⊕ Fin (a+c) × Fin (s+1)

def priv : Priv a c s ≃ Fin (A a c s) := Fintype.equivFinOfCardEq (by simp [A,mul_comm])
def edge : Edge a c s ≃ Fin (A a c s + (a+c)) := Fintype.equivFinOfCardEq (by simp [A]; ring)
abbrev root := (TwoPole.splitRoot P).symm

abbrev New (P : Tile a c r) (s : ℕ) := Role (A a c s) P.newRoots

def old : Role a r → New P s :=
  Sum.map (root P ∘ Sum.inl) (priv s ∘ Sum.inl)
def pole (b : P.Used) : New P s := .inl (root P (.inr b))
def inner (e : Fin (a+c)) (i : Fin s) : New P s := .inr (priv s (.inr (e,i)))

def pos (e : Fin (a+c)) (i : Fin (s+2)) : New P s :=
  if h : i.val = 0 then old P s (P.left e) else if h' : i.val = s+1 then old P s (P.right e)
  else inner P s e ⟨i.val-1,by omega⟩

@[simp] lemma pos_start (e : Fin (a+c)) : pos P s e 0 = old P s (P.left e) := by simp [pos]
@[simp] lemma pos_end (e : Fin (a+c)) : pos P s e (Fin.last (s+1)) = old P s (P.right e) := by simp [pos]
@[simp] lemma pos_inner (e : Fin (a+c)) (i : Fin s) :
    pos P s e i.castSucc.succ = inner P s e i := by simp [pos,i.isLt.ne]

/-- Natural (not yet color-sorted) edge directions. -/
def ends : Edge a c s → New P s × New P s
  | .inl i => (pole P s (TwoPole.colorOf P i), old P s (.inr i))
  | .inr (e,i) => (pos P s e i.castSucc, pos P s e i.succ)

/-- Both injections into the one-petal reference dual. -/
def evalV : New P s → DV (Role a r) (Fin (a+c)) s
  | .inl k => match (root P).symm k with
    | .inl r => .inl (.inl (.inl r))
    | .inr b => .inl (.inr b.val)
  | .inr k => match (priv s).symm k with
    | .inl i => .inl (.inl (.inr i))
    | .inr w => .inr w

def evalE : Edge a c s → DE (Role a r) (Fin (a+c)) s := Sum.map Sum.inr id

@[simp] lemma eval_old (v : Role a r) : evalV P s (old P s v) = .inl (.inl v) := by
  cases v <;> simp [old,evalV]
@[simp] lemma eval_pole (b : P.Used) : evalV P s (pole P s b) = .inl (.inr b.val) := by simp [pole,evalV]
@[simp] lemma eval_inner (e i) : evalV P s (inner P s e i) = .inr (e,i) := by simp [inner,evalV]
@[simp] lemma eval_pos (e i) : evalV P s (pos P s e i) = atPos P.roleFrame s e i := by
  unfold pos atPos; split_ifs <;> simp [roleFrame]

lemma eval_ends (z) : Prod.map (evalV P s) (evalV P s) (ends P s z) =
    endsD P.roleFrame s (evalE s z) := by
  rcases z with i|⟨e,i⟩
  · exact Prod.ext (eval_pole P s _) (eval_old P s (.inr i))
  · exact Prod.ext (eval_pos P s ..) (eval_pos P s ..)

def tag (u : New P s) := sideD P.roleFrame s (evalV P s u)
def L (z : Edge a c s) := if tag P s (ends P s z).1 then (ends P s z).2 else (ends P s z).1
def R (z : Edge a c s) := if tag P s (ends P s z).1 then (ends P s z).1 else (ends P s z).2

lemma eval_L (z) : evalV P s (L P s z) = (dual P.roleFrame s).src (evalE s z) := by
  unfold L tag; rw [apply_ite (evalV P s)]; simp only [dual,← eval_ends P,Prod.map_fst,Prod.map_snd]
lemma eval_R (z) : evalV P s (R P s z) = (dual P.roleFrame s).dst (evalE s z) := by
  unfold R tag; rw [apply_ite (evalV P s)]; simp only [dual,← eval_ends P,Prod.map_fst,Prod.map_snd]

lemma simple : Injective (fun z ↦ (L P s z,R P s z)) := by
  have ord (z) : s(L P s z,R P s z) = s((ends P s z).1,(ends P s z).2) := by
    simp only [L,R]; split <;> first | rfl | exact Sym2.eq_swap
  intro z w h
  have h' := congrArg (fun p : New P s × New P s ↦ s(p.1,p.2)) h
  dsimp only at h'; rw [ord,ord] at h'
  have he := congrArg (Sym2.map (evalV P s)) h'
  have hfinal : evalE (r := r) s z = evalE s w := by
    apply dual_ends_injective (F := P.roleFrame) P.injective s
    simpa only [← eval_ends P,Prod.map_fst,Prod.map_snd,Sym2.map_mk] using he
  exact Sum.inr_injective.sumMap injective_id hfinal

lemma has_private (z : Edge a c s) : ∃ k, (ends P s z).1 = .inr k ∨ (ends P s z).2 = .inr k := by
  rcases z with i|⟨e,i⟩
  · exact ⟨_,.inr rfl⟩
  by_cases h₀ : i.val = 0
  · by_cases hs : s = 0
    · subst s; obtain ⟨k,h|h⟩ := P.private_end e
      · refine ⟨priv 0 (.inl k),.inl ?_⟩; simp [ends,pos,h,old]
      · refine ⟨priv 0 (.inl k),.inr ?_⟩; simp [ends,pos,h,old]
    · refine ⟨priv s (.inr (e,⟨0,by omega⟩)),.inr ?_⟩; simp [ends,pos,h₀,hs,inner]
  · refine ⟨priv s (.inr (e,⟨i.val-1,by omega⟩)),.inl ?_⟩; simp [ends,pos,h₀,i.isLt.ne,inner]

lemma covered (u : New P s) : ∃ z, u = (ends P s z).1 ∨ u = (ends P s z).2 := by
  have oldCov (x : Role a r) : ∃ z, old P s x = (ends P s z).1 ∨ old P s x = (ends P s z).2 := by
    obtain ⟨e,rfl|rfl⟩ := P.covered x
    · exact ⟨.inr (e,0),.inl (pos_start P s e).symm⟩
    · exact ⟨.inr (e,Fin.last s),.inr (pos_end P s e).symm⟩
  rcases u with k|k
  · obtain ⟨i|b,rfl⟩ := (root P).surjective k
    · exact oldCov (.inl i)
    · obtain ⟨i,hi⟩ := b.prop
      exact ⟨.inl i,.inl (congrArg (pole P s) (Subtype.ext hi.symm))⟩
  · obtain ⟨i|⟨e,j⟩,rfl⟩ := (priv s).surjective k
    · exact oldCov (.inr i)
    · exact ⟨.inr (e,j.castSucc),.inr (pos_inner P s e j).symm⟩

end Split
open Split
variable {a c r : ℕ}

/-- There are `a+s*(a+c)` private roles and `(s+1)*(a+c)+a` edges,
so the new edge excess over the private count is exactly `a+c`. -/
def dualTile (P : Tile a c r) (s : ℕ) : Tile (A a c s) (a+c) P.newRoots where
  left i := L P s ((edge s).symm i)
  right i := R P s ((edge s).symm i)
  tag := Split.tag P s
  tag_left i := by rw [Split.tag,eval_L]; apply (dual P.roleFrame s).src_side
  tag_right i := by rw [Split.tag,eval_R]; apply (dual P.roleFrame s).dst_side
  injective := (simple P s).comp (edge s).symm.injective
  private_end i := by
    obtain ⟨k,h⟩ := has_private P s ((edge s).symm i)
    exact ⟨k, by dsimp only [L,R]; split <;> first | exact h | exact h.symm⟩
  covered u := by
    obtain ⟨z,h⟩ := Split.covered P s u
    exact ⟨edge s z,by simp only [Equiv.symm_apply_apply,L,R]; split <;> first | exact h | exact h.symm⟩

end
end E571Work.Tile
