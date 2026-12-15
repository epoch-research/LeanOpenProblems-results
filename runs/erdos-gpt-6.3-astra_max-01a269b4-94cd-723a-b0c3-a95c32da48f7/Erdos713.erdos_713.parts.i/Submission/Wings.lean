import Submission.Trace

/-!
# Two wings

The first and fifth strokes of a wing have the same labels. The two
wings in a duet have a common starting point, and share the labels of
their middle three strokes. Ranks 49 and 61 respectively mean that the
initial point together with all distinct label slots achieve full rank.
-/
namespace EP713
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {F : Canvas V}

lemma Stroke.same_colors {s t : Stroke V} (h : t.label = s.label) : t.colors = s.colors := by
  rw [colors,colors,h]

lemma Stroke.Good.decode {s : Stroke V} (h : s.Good F) : Knows F.d s.pts s.colors := by
  have t := (h.trace.path (Nat.zero_le 12)).eq
  refine ⟨?_⟩
  dcalc [t,F.D.up s.pts s.colors,F.D.add1 (s.p 0) (s.colors ∪ s.pts),
    F.D.up (s.colors ∪ s.pts) {s.p 0},h.gen (Nat.zero_le 12),h.rank]

structure Wing (V : Type) where
  a : Stroke V
  b : Stroke V
  c : Stroke V
  d : Stroke V
  e : Stroke V

abbrev Frame := Option (Fin 5 × Fin 12)
abbrev Beat := Option (Bool × Fin 5 × Fin 12)

namespace Wing
variable (w : Wing V)

def mid := w.b.colors ∪ w.c.colors ∪ w.d.colors
def seed := insert (w.a.p 0) (w.a.colors ∪ w.mid)
def get (i : Fin 5) := match i.val with
  | 0 => w.a
  | 1 => w.b
  | 2 => w.c
  | 3 => w.d
  | _ => w.e

def atFrame : Frame → V
  | none => w.a.p 0
  | some (i,n) => (w.get i).p (n.val+1)

def map (f : V → V) : Wing V :=
  ⟨w.a.map f,w.b.map f,w.c.map f,w.d.map f,w.e.map f⟩

structure Ok (F : Canvas V) : Prop where
  ha : w.a.Good F
  hb : w.b.Good F
  hc : w.c.Good F
  hd : w.d.Good F
  he : w.e.Good F
  ab : w.b.p 0 = w.a.p 12
  bc : w.c.p 0 = w.b.p 12
  cd : w.d.p 0 = w.c.p 12
  de : w.e.p 0 = w.d.p 12
  ea : w.e.label = w.a.label
  gen : F.d w.seed = 49

lemma map_mid (f : V → V) : (w.map f).mid = w.mid.image f := by
  simp only [map,mid,Stroke.map_colors,image_union]
lemma map_seed (f : V → V) : (w.map f).seed = w.seed.image f := by
  simp only [map,seed,mid,Stroke.map_colors,Stroke.map_p,image_union,image_insert]

variable {w}
lemma Ok.map (h : w.Ok F) {f : V → V} {S T : Finset V} (hf : CopyOver F.G F.d S T f)
    (hm : Maps F.a f) : (w.map f).Ok F where
  ha := h.ha.map hf hm
  hb := h.hb.map hf hm
  hc := h.hc.map hf hm
  hd := h.hd.map hf hm
  he := h.he.map hf hm
  ab := congrArg f h.ab
  bc := congrArg f h.bc
  cd := congrArg f h.cd
  de := congrArg f h.de
  ea := congrArg (f ∘ ·) h.ea
  gen := by rw [map_seed,hf.dim,h.gen]

lemma Ok.good (h : w.Ok F) (i : Fin 5) : (w.get i).Good F := by
  fin_cases i
  · exact h.ha
  · exact h.hb
  · exact h.hc
  · exact h.hd
  · exact h.he

lemma Ok.chain (h : w.Ok F) (i : Fin 5) :
    (w.get i).p 0 = if i = 0 then w.a.p 0 else (w.get (i-1)).p 12 := by
  fin_cases i
  · rfl
  · exact h.ab
  · exact h.bc
  · exact h.cd
  · exact h.de

lemma Ok.mid_rank (h : w.Ok F) : F.d w.mid = 36 := by
  have a : F.d w.mid ≤ 36 := by
    unfold mid
    linarith only [F.D.sub (w.b.colors ∪ w.c.colors) w.d.colors,F.D.sub w.b.colors w.c.colors,
      h.hb.colors,h.hc.colors,h.hd.colors]
  have b := h.gen
  unfold seed at b
  dcalc [a,b,F.D.sub (insert (w.a.p 0) w.a.colors) w.mid,h.ha.gen (Nat.zero_le 12)]

end Wing

structure Duet (F : Canvas V) (w t : Wing V) : Prop where
  left : w.Ok F
  right : t.Ok F
  source : t.a.p 0 = w.a.p 0
  sb : t.b.label = w.b.label
  sc : t.c.label = w.c.label
  sd : t.d.label = w.d.label
  gen : F.d (w.seed ∪ t.a.colors) = 61
  out : w.e.p 12 ≠ t.e.p 12

namespace Duet
variable {w t : Wing V}

lemma mid (h : Duet F w t) : t.mid = w.mid := by
  rw [Wing.mid,Wing.mid,Stroke.same_colors h.sb,Stroke.same_colors h.sc,Stroke.same_colors h.sd]

lemma flip (h : Duet F w t) : Duet F t w := by
  refine ⟨h.right,h.left,h.source.symm,h.sb.symm,h.sc.symm,h.sd.symm,?_,h.out.symm⟩
  have a := h.gen
  rw [Wing.seed] at a ⊢
  rw [h.mid,h.source]
  dcalc [a]
end Duet

/-- The index family of all the positions other than the common start
is two times five times twelve. -/
def seen (x : V) (S : Bool → Fin 5 → Stroke V) : Beat → V
  | none => x
  | some (w,i,n) => (S w i).p (n.val+1)

def team (w t : Wing V) (b : Bool) := if b then t else w

def showWing (w t : Wing V) (b : Bool) (i : Fin 5) := (team w t b).get i

end
end EP713
