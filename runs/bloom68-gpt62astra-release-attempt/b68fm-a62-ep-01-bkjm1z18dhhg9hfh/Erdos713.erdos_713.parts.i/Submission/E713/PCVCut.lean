import Submission.E713.PCVTriples

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! One raw index per ordered ambiguous pair that admits two unspoiled
completions. The two chosen palettes are not required to agree or to be disjoint. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PCV
variable {V : Type} [Fintype V] {G : SimpleGraph V}

abbrev Raw (G : SimpleGraph V) := {p // Usable G p}
namespace Raw
variable (i : Raw G)
abbrev x := i.val.1
abbrev y := i.val.2
def z := i.property.choose
def w := i.property.choose_spec.choose
lemma chosen : i.z ≠ i.w ∧ GoodTriple G {i.x,i.y,i.z} ∧ GoodTriple G {i.x,i.y,i.w} :=
  i.property.choose_spec.choose_spec
lemma first : Candidate G {i.x,i.y,i.z} := i.chosen.2.1.1
lemma second : Candidate G {i.x,i.y,i.w} := i.chosen.2.2.1
lemma dist_z : i.x ≠ i.y ∧ i.x ≠ i.z ∧ i.y ≠ i.z := card_triple_eq_three_iff.mp i.first.size
lemma dist_w : i.x ≠ i.y ∧ i.x ≠ i.w ∧ i.y ≠ i.w := card_triple_eq_three_iff.mp i.second.size

def pick (p : V × V) : Bool → V | false => p.1 | true => p.2
def pal : Bool → Bool → V | false => pick i.first.pal | true => pick i.second.pal

lemma pal_ne (b : Bool) : i.pal b false ≠ i.pal b true := by cases b; exacts [i.first.pal_ne,i.second.pal_ne]
private lemma near {U : Finset V} (c : Candidate G U) {v : V} (hv : v ∈ U) (e : Bool) :
    G.Adj v (pick c.pal e) := by cases e; exacts [(c.sees hv).1,(c.sees hv).2]
lemma ax (b e : Bool) : G.Adj i.x (i.pal b e) := by cases b <;> apply near <;> simp
lemma ay (b e : Bool) : G.Adj i.y (i.pal b e) := by cases b <;> apply near <;> simp
lemma az (e : Bool) : G.Adj i.z (i.pal false e) := near i.first (by simp) e
lemma aw (e : Bool) : G.Adj i.w (i.pal true e) := near i.second (by simp) e

/-- In particular the alternate palette cannot hit the first private row
(and conversely), since *all* witnesses see the moving `x`. -/
lemma outside (b e : Bool) : i.pal b e ≠ i.x ∧ i.pal b e ≠ i.y ∧ i.pal b e ≠ i.z ∧ i.pal b e ≠ i.w := by
  have nxz := i.chosen.2.1.2 (i.x,i.z) (mem_offDiag.mpr ⟨by simp,by simp,i.dist_z.2.1⟩)
  have nxw := i.chosen.2.2.2 (i.x,i.w) (mem_offDiag.mpr ⟨by simp,by simp,i.dist_w.2.1⟩)
  exact ⟨(i.ax b e).ne',(i.ay b e).ne',fun h ↦ nxz (h ▸ i.ax b e),fun h ↦ nxw (h ▸ i.ax b e)⟩

lemma ext_xy {i j : Raw G} (hx : i.x = j.x) (hy : i.y = j.y) : i = j := Subtype.ext (Prod.ext hx hy)
end Raw

def prescribe (i : Raw G) : Fin 8 → V :=
  ![i.x,i.y,i.z,i.w,i.pal false false,i.pal false true,i.pal true false,i.pal true true]
lemma consistent (i : Raw G) (j k : Fin 8) (he : prescribe i j = prescribe i k) :
    min j.val 4 = min k.val 4 := by
  let label (v : V) := if v = i.x then 0 else if v = i.y then 1 else if v = i.z then 2 else
    if v = i.w then 3 else (4 : ℕ)
  have last (b e) : label (i.pal b e) = 4 := by
    obtain ⟨a,c,d,f⟩ := i.outside b e; simp [label,a,c,d,f]
  have reads (r : Fin 8) : label (prescribe i r) = min r.val 4 := by
    fin_cases r <;> simp [prescribe] <;> first | exact last _ _ | simp [label,i.dist_z.1.symm,i.dist_z.2.1.symm,
      i.dist_z.2.2.symm,i.dist_w.2.1.symm,i.dist_w.2.2.symm,i.chosen.1.symm]
  exact (reads j).symm.trans ((congrArg label he).trans (reads k))

abbrev Kept (G : SimpleGraph V) (c : V → Fin 5) := {i : Raw G // MatchColor prescribe c i}
def entries (G : SimpleGraph V) (c : V → Fin 5) : Entries G (Kept G c) where
  x i := i.val.x
  y i := i.val.y
  z i := i.val.z
  w i := i.val.w
  pal i := i.val.pal
  color := c
  cx i := Fin.ext (i.property 0)
  cy i := Fin.ext (i.property 1)
  cz i := Fin.ext (i.property 2)
  cw i := Fin.ext (i.property 3)
  cp i b e := by cases b <;> cases e; exacts [Fin.ext (i.property 4),Fin.ext (i.property 5),
                                               Fin.ext (i.property 6),Fin.ext (i.property 7)]
  pal_ne i := i.val.pal_ne
  ax i := i.val.ax
  ay i := i.val.ay
  az i := i.val.az
  aw i := i.val.aw

end Erdos713Partial.Prism.PCV
