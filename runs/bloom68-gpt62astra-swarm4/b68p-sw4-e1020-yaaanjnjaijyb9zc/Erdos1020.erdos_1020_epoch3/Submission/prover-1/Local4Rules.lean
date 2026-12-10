import Submission.Local4Readout

/-! # Witnessed affine rows on the 205 footprints

Every row has a small geometric witness, checked on actual labelled sets. `Good`
uses rational averages. The optional leading row is a hypothesis only in mode `false`;
the all-ones-only rows can be used only in mode `true`.
-/
namespace Erdos1020.Local4
open Finset Linear
set_option maxRecDepth 4096
abbrev Gate (can : Bool) (A R : Fam) : Prop := if can then OneArm A R else Leading A R
abbrev Row := Packed.Row 205

def lower (i : I) : Row := ⟨[],[(i,1)],0⟩
def upper (i : I) : Row := ⟨[(i,1)],[],1⟩
def zeroAt (i : I) : Row := ⟨[(i,1)],[],0⟩
def oneAt (i : I) : Row := ⟨[],[(i,1)],-1⟩
def less (a b : I) : Row := ⟨[(a,1)],[(b,1)],0⟩
def two (a b c : I) : Row := ⟨[(a,1)],[(b,1),(c,1)],0⟩
def unitSum (a b : I) : Row := ⟨[(a,1),(b,1)],[],1⟩

inductive Fact where
  | lo (i : I) | hi (i : I) | hole (i : I) | block (i : I) (j : B) | arm (i : I) (j : B)
  | double (i : I) (j k : B) | nonarm (i : I) (x : V) | awayS (i : I) | awayF (i : I)
  | up (a b : I) (x : V) | shiftS (a b : I) (x y : V) | shiftM (a b : I) (x y : V)
  | split (u b c : I) (e d : Edge) | match5 (a u v : I) (e d : Edge) | leading
  deriving Inhabited

def Fact.row : Fact → Row
  | .lo i => lower i | .hi i => upper i | .hole i | .block i _ | .arm i _
  | .double i _ _ | .awayS i => zeroAt i
  | .nonarm i _ | .awayF i => oneAt i
  | .up a b _ => unitSum a b | .shiftS a b _ _ => less a b | .shiftM a b _ _ => less b a
  | .split u b c _ _ => two u b c | .match5 a u v _ _ => two a u v | .leading => leadRow

def Fact.valid (can : Bool) : Fact → Bool
  | .lo _ | .hi _ => true
  | .hole i => decide (rep i = Local4.hole)
  | .block i j => decide (rep i = Local4.block j)
  | .arm i j => decide (rep i = insert (Local4.arm j) Local4.hole)
  | .double i j k => decide (rep i = Local4.block j ∪ Local4.block k ∧
      Disjoint (Local4.block j) (Local4.block k) ∧ (Local4.block j ∪ Local4.block k).card = 8)
  | .nonarm i x => decide (can = true ∧ rep i = insert x Local4.hole ∧ x ∉ Local4.hole ∪ centers ∧ (insert x Local4.hole).card = 4)
  | .awayS i => decide (can = true ∧ (rep i).card = 3 ∧ Disjoint (rep i) Local4.hole ∧ Disjoint (rep i) centers)
  | .awayF i => decide (can = true ∧ (rep i).card = 4 ∧ Disjoint (rep i) Local4.hole ∧ Disjoint (rep i) centers)
  | .up a b x => decide ((rep a).card = 3 ∧ x ∉ rep a ∧ key (insert x (rep a)) = key (rep b))
  | .shiftS a b x y => decide (can = true ∧ (rep a).card = 3 ∧ x ∈ rep a ∧ y ∉ rep a ∧
      (y ∈ Local4.hole ∪ centers ∧ x ∉ Local4.hole ∪ centers) ∧ key (insert y ((rep a).erase x)) = key (rep b))
  | .shiftM a b x y => decide (can = true ∧ (rep a).card ≠ 3 ∧ x ∈ rep a ∧ y ∉ rep a ∧
      (y ∈ Local4.hole ∪ centers ∧ x ∉ Local4.hole ∪ centers) ∧ key (insert y ((rep a).erase x)) = key (rep b))
  | .split u b c e d => decide ((rep u).card = 8 ∧ e.card = 4 ∧ d.card = 4 ∧ Disjoint e d ∧
      e ∪ d = rep u ∧ key e = key (rep b) ∧ key d = key (rep c))
  | .match5 a u v e d => decide (e.card = 3 ∧ (rep u).card = 8 ∧ d.card = 8 ∧ Disjoint e (rep u) ∧
      Disjoint e d ∧ Disjoint (rep u) d ∧ key e = key (rep a) ∧ key d = key (rep v))
  | .leading => !can

private theorem gate_true {A R can} (hg : Gate can A R) (hc : can = true) : OneArm A R := by simpa [Gate,hc] using hg

theorem Fact.sound {A R : Fam} (h : Admissible A R) {can : Bool} (hg : Gate can A R) (f : Fact)
    (hv : f.valid can) : Good (zvec A R) f.row := by
  cases f <;> simp only [Fact.row,Good,lower,upper,zeroAt,oneAt,less,two,unitSum,dot_cons,dot_nil,
    Nat.cast_one,one_mul,add_zero,Int.cast_zero,Int.cast_one,Int.cast_neg,zvec] <;>
    simp only [Fact.valid,decide_eq_true_eq,Bool.not_eq_true'] at hv
  case lo i => exact score_lo ..
  case hi i => simpa using score_hi A R (rep i)
  case hole i => rw [hv,holeRow h]
  case block i j => rw [hv,blockRow h]
  case arm i j => rw [hv,armRow h]
  case double i j k => rw [hv.1,doubleBlockRow h j k hv.2.1 hv.2.2]
  case nonarm i x => obtain ⟨hc,hi,hx,he⟩ := hv; rw [hi,nonarmRow (gate_true hg hc) x hx he]; norm_num
  case awayS i => obtain ⟨hc,he,hd,ht⟩ := hv; simp [awayRow (gate_true hg hc) _ hd ht (.inl he),he]
  case awayF i => obtain ⟨hc,he,hd,ht⟩ := hv; simp [awayRow (gate_true hg hc) _ hd ht (.inr he),he]
  case up a b x => obtain ⟨ha,hx,hk⟩ := hv; simpa [score_congr A R hk] using upRow h _ x hx ha
  case shiftS a b x y =>
    obtain ⟨hc,ha,hx,hy,hp,hk⟩ := hv
    simpa only [ha,if_true,score_congr A R hk] using shiftRow (A:=A) (R:=R) (gate_true hg hc) (rep a) x y hx hy hp
  case shiftM a b x y =>
    obtain ⟨hc,ha,hx,hy,hp,hk⟩ := hv
    simpa only [ha,if_false,score_congr A R hk] using shiftRow (A:=A) (R:=R) (gate_true hg hc) (rep a) x y hx hy hp
  case split u b c e d =>
    obtain ⟨hu,he,hd,h₁,h₂,h₃,h₄⟩ := hv
    simpa only [score_congr A R h₃,score_congr A R h₄] using splitRow A R hu he hd h₁ h₂
  case match5 a u v e d =>
    obtain ⟨he,hu,hd,h₁,h₂,h₃,h₄,h₅⟩ := hv
    simpa only [score_congr A R h₄,score_congr A R h₅] using matchRow h he hu hd h₁ h₂ h₃
  case leading => exact good_lead h (by simpa [Gate,hv] using hg)

theorem source_combo {A R : Fam} (h : Admissible A R) {can} (hg : Gate can A R) (facts : Array Fact)
    (hv : facts.all (Fact.valid can)) (ys : List (ℕ × ℕ)) :
    Good (zvec A R) (Packed.combination (facts.map Fact.row) ys) := by
  apply good_combination _ ys
  intro r hr; obtain ⟨f,hf,rfl⟩ := Array.mem_map.mp hr
  exact f.sound h hg (Array.all_eq_true'.mp hv f hf)

end Erdos1020.Local4
