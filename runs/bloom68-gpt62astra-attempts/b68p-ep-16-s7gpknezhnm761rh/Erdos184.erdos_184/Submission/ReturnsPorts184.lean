import Submission.Network184
import Submission.Fans184
import Submission.SmoothMass184

/-! # Physical ports of a ribbon

A gap is indexed in `Fin (length + 1)`, using `Fin.cases` to read the arriving
port and `Fin.lastCases` to read the departing port. The thread identifies the
two node labels even when there are no hops. -/
namespace EG184.Returning
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
  {F : Fans J B P} {D : Ready F} {R : Sketch D}

abbrev Idx (D : Ready F) := Fin D.rs.length
abbrev rib (D : Ready F) (i : Idx D) := D.rs.get i
abbrev Pos (R : Sketch D) := Positions R.routes
abbrev hop (R : Sketch D) (j : Pos R) := hopAt R.routes j
abbrev Gap (R : Sketch D) := Σ i : Idx D, Fin ((R.routes i).length + 1)

def passive (P : Painted J B) := J.U \ active J B.Z P.col

def palette (P : Painted J B) (g : Bool) := colorSet J P.col (Ycol g)

def LinkBand (P : Painted J B) (g : Bool) (v : V) : Prop := P.col v = Mcol g ∨ v ∈ B.Z

theorem band_inactive {g : Bool} {v : V} (h : LinkBand P g v) : v ∉ active J B.Z P.col := by
  intro ha
  rcases h with hm | hz
  · have := hm.symm.trans (mem_filter.mp ha).2
    cases g <;> contradiction
  · exact (mem_sdiff.mp (mem_filter.mp ha).1).2 hz

theorem palette_passive (g : Bool) : palette P g ⊆ passive P := by
  intro v hv
  obtain ⟨hu,hy⟩ := mem_filter.mp hv
  refine mem_sdiff.mpr ⟨hu, fun ha => ?_⟩
  have := hy.symm.trans (mem_filter.mp ha).2
  cases g <;> contradiction

theorem band_not_palette {g : Bool} {v : V} (h : LinkBand P g v) (b : Bool) : v ∉ palette P b \ B.Z := by
  intro hv
  obtain ⟨hy,hz⟩ := mem_sdiff.mp hv
  rcases h with hm | he
  · have := hm.symm.trans (mem_filter.mp hy).2
    cases g <;> cases b <;> contradiction
  · exact hz he

/-- At a singleton node the equation, rather than a capacity or a cluster,
completely determines the port. -/
def Located (P : Painted J B) : Node V → V → Prop
  | .inl c, v => c ∈ J.cl ∧ v ∈ c ∩ passive P
  | .inr h, v => v = h

theorem tip_loc (T : EndpointAssignment D) (o : D.EndIndex) :
    Located P (.inl (J.cell (D.endVertex o))) (T.tip o) := by
  have ha := D.endVertex_active o
  have hr := (mem_inter.mp (mem_sdiff.mp (F.spec _ ha _ (T.mem o))).1)
  exact ⟨(J.core_spec (mem_sdiff.mp (mem_filter.mp ha).1).1).1,
    mem_inter.mpr ⟨(mem_filter.mp hr.1).1,palette_passive _ hr.2⟩⟩

theorem tip_palette (T : EndpointAssignment D) (o : D.EndIndex) :
    T.tip o ∈ palette P (rib D o.1).side \ B.Z := by
  have hr := mem_sdiff.mp (F.spec _ (D.endVertex_active o) _ (T.mem o))
  exact mem_sdiff.mpr ⟨(mem_inter.mp hr.1).2,hr.2⟩

structure LinkFacts (P : Painted J B) (k : Key V) (a : Tri V) (g : Bool) : Prop where
  left : Located P (.inl k.1) a.1
  right : Located P k.2 a.2.2
  band₁ : LinkBand P g a.1
  band₂ : LinkBand P g a.2.1
  band₃ : LinkBand P g a.2.2
  edge₁ : s(a.1,a.2.1) ∈ J.E
  edge₂ : s(a.2.1,a.2.2) ∈ J.E

theorem link_facts (L : Links R) (j : Pos R) :
    LinkFacts P (hop R j).key (L.link j) (rib D j.1).side := by
  obtain ⟨ha,hcol⟩ := mem_filter.mp (L.ok j)
  obtain ⟨⟨hx,_,hy⟩,_,he₁,he₂⟩ := (Smoothing.atom_spec J).mp ha
  have hk := R.known j
  generalize (hop R j).key = k at *
  rcases k with ⟨c,n⟩
  have lx : LinkBand P (rib D j.1).side (L.link j).1 := Or.inl hcol.1
  have left : Located P (.inl c) (L.link j).1 := ⟨(mem_product.mp hk).1,
    mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_sdiff.mpr ⟨(J.onE _ _ he₁).1,band_inactive lx⟩⟩⟩
  refine ⟨left, ?_, lx, Or.inl hcol.2.1, ?_, he₁, he₂⟩
  · cases n with
    | inl d =>
      have ly : LinkBand P (rib D j.1).side (L.link j).2.2 := Or.inl (hcol.2.2 trivial)
      exact ⟨((Smoothing.key_inl J).mp hk).2, mem_inter.mpr ⟨(mem_sdiff.mp hy).1,
        mem_sdiff.mpr ⟨(J.onE _ _ he₂).2.1,band_inactive ly⟩⟩⟩
    | inr y => simpa [Located,Scene.right,((Smoothing.key_inr J).mp hk).2] using hy
  · cases n with
    | inl d => exact Or.inl (hcol.2.2 trivial)
    | inr y =>
      have hh := ((Smoothing.key_inr J).mp hk).2
      have eq : (L.link j).2.2 = y := by simpa [Scene.right,hh] using hy
      exact Or.inr (eq ▸ (mem_inter.mp (B.hsub hh)).1)

def depart (L : Links R) (j : Pos R) := if (hop R j).back then (L.link j).2.2 else (L.link j).1
def arrive (L : Links R) (j : Pos R) := if (hop R j).back then (L.link j).1 else (L.link j).2.2

theorem depart_loc (L : Links R) (j : Pos R) : Located P (hop R j).src (depart L j) := by
  have f := link_facts L j
  cases hb : (hop R j).back <;> simp only [depart,Hop.src,hb,Bool.false_eq_true,↓reduceIte]
  · exact f.left
  · exact f.right

theorem arrive_loc (L : Links R) (j : Pos R) : Located P (hop R j).dst (arrive L j) := by
  have f := link_facts L j
  cases hb : (hop R j).back <;> simp only [arrive,Hop.dst,hb,Bool.false_eq_true,↓reduceIte]
  · exact f.right
  · exact f.left

/-- The event in the physical link load, which deliberately excludes the
singleton right port. -/
def Hit (L : Links R) (j : Pos R) (v : V) : Prop := (L.link j).1 = v ∨
  (ordinary (hop R j).key.2 ∧ (L.link j).2.2 = v)

theorem hit_depart (L : Links R) (j : Pos R) (ho : ordinary (hop R j).src) : Hit L j (depart L j) := by
  cases hb : (hop R j).back <;> simp [Hop.src,depart,Hit,hb] at *
  exact Or.inr ho

theorem hit_arrive (L : Links R) (j : Pos R) (ho : ordinary (hop R j).dst) : Hit L j (arrive L j) := by
  cases hb : (hop R j).back <;> simp [Hop.dst,arrive,Hit,hb] at *
  exact Or.inr ho

private theorem thread_nodes {a b : Node V} {s : List (Hop V)} (h : Thread a b s) :
    a :: s.map Hop.dst = s.map Hop.src ++ [b] := by
  induction s generalizing a with
  | nil => simpa only [List.map_nil,List.nil_append,List.cons.injEq,and_true, Thread] using h
  | cons hd tl ih => exact congrArg₂ List.cons h.1 (ih h.2)

private theorem thread_junctions {a b : Node V} {s : List (Hop V)} (h : Thread a b s) :
    (Fin.cases a (fun j : Fin s.length => (s.get j).dst) : Fin (s.length+1) → Node V) =
      Fin.lastCases b (fun j => (s.get j).src) := by
  apply List.ofFn_inj.mp
  rw [List.ofFn_succ,List.ofFn_succ' (Fin.lastCases b _)]
  simp only [Fin.cases_zero,Fin.cases_succ,Fin.lastCases_last,Fin.lastCases_castSucc,List.concat_eq_append]
  change a :: List.ofFn (Hop.dst ∘ s.get) = List.ofFn (Hop.src ∘ s.get) ++ [b]
  simpa only [← List.map_ofFn,List.ofFn_get] using thread_nodes h

def nodeAt (R : Sketch D) (j : Gap R) : Node V := Fin.cases (.inl (J.cell (rib D j.1).start))
  (fun k => (hop R ⟨j.1,k⟩).dst) j.2

def srcAt (L : Links R) (T : EndpointAssignment D) (j : Gap R) : V :=
  Fin.cases (T.tip₁ j.1) (fun k => arrive L ⟨j.1,k⟩) j.2

def dstAt (L : Links R) (T : EndpointAssignment D) (j : Gap R) : V :=
  Fin.lastCases (T.tip₂ j.1) (fun k => depart L ⟨j.1,k⟩) j.2

@[simp] theorem node_zero (i : Idx D) : nodeAt R ⟨i,0⟩ = .inl (J.cell (rib D i).start) := rfl
@[simp] theorem node_succ (j : Pos R) : nodeAt R ⟨j.1,j.2.succ⟩ = (hop R j).dst := by simp [nodeAt]
@[simp] theorem node_last (i : Idx D) : nodeAt R ⟨i,Fin.last _⟩ = .inl (J.cell (rib D i).stop) := by
  simpa only [nodeAt,hop,hopAt,rib,Fin.lastCases_last] using congrFun (thread_junctions (R.chain i)) (Fin.last _)
@[simp] theorem node_cast (j : Pos R) : nodeAt R ⟨j.1,j.2.castSucc⟩ = (hop R j).src := by
  simpa only [nodeAt,hop,hopAt,rib,Fin.lastCases_castSucc] using congrFun (thread_junctions (R.chain j.1)) j.2.castSucc

@[simp] theorem src_zero (L : Links R) (T : EndpointAssignment D) (i : Idx D) :
    srcAt L T ⟨i,0⟩ = T.tip₁ i := rfl
@[simp] theorem src_succ (L : Links R) (T : EndpointAssignment D) (j : Pos R) :
    srcAt L T ⟨j.1,j.2.succ⟩ = arrive L j := by simp [srcAt]
@[simp] theorem dst_last (L : Links R) (T : EndpointAssignment D) (i : Idx D) :
    dstAt L T ⟨i,Fin.last _⟩ = T.tip₂ i := by simp [dstAt]
@[simp] theorem dst_cast (L : Links R) (T : EndpointAssignment D) (j : Pos R) :
    dstAt L T ⟨j.1,j.2.castSucc⟩ = depart L j := by simp [dstAt]

theorem src_loc (L : Links R) (T : EndpointAssignment D) (j : Gap R) : Located P (nodeAt R j) (srcAt L T j) := by
  rcases j with ⟨i,k⟩
  induction k using Fin.cases with
  | zero => exact tip_loc T (i,false)
  | succ k => rw [node_succ (R := R) ⟨i,k⟩, src_succ L T ⟨i,k⟩]; exact arrive_loc ..

theorem dst_loc (L : Links R) (T : EndpointAssignment D) (j : Gap R) : Located P (nodeAt R j) (dstAt L T j) := by
  rcases j with ⟨i,k⟩
  induction k using Fin.lastCases with
  | last => rw [node_last, dst_last]; exact tip_loc T (i,true)
  | cast k => rw [node_cast (R := R) ⟨i,k⟩,dst_cast L T ⟨i,k⟩]; exact depart_loc ..

end
end EG184.Returning
