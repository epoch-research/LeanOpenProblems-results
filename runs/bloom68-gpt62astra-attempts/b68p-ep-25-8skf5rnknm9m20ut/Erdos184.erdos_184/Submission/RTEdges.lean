import Submission.RTCenters

/-! Edge sets of the assigned routes. Links are entirely outside the core;
the remaining edges have a terminal in `X` and a center in `Y`. -/
namespace EG184.RT.Centers
open Finset Links

variable {P : Finset (List ℕ)} {g : ℕ → ℕ} {I Y : Finset ℕ} {F E : Edges}
variable {T : Family P g I} {L : Links T F} (C : Centers L Y E)

abbrev FromLink (L : Links T F) (p : ↥P) (e : Sym2 ℕ) :=
  ∃ i < (T p).n, e = s(L.left p i,L.right p i)

abbrev FromJoin (p : ↥P) (e : Sym2 ℕ) :=
  ∃ i, (p,i) ∈ L.active ∧ ∃ x, L.Touch (p,i) x ∧ e = s(x,C.point (p,i))

noncomputable def route (p : ↥P) : Edges := by
  classical exact E.filter (fun e => FromLink L p e ∨ C.FromJoin p e)

theorem mem_route {e : Sym2 ℕ} {p : ↥P} : e ∈ C.route p ↔ e ∈ E ∧ (FromLink L p e ∨ C.FromJoin p e) :=
  by classical exact mem_filter

theorem sub {p : ↥P} : C.route p ⊆ E := fun _ h => (C.mem_route.mp h).1

theorem at_terminal {k : Site P} (hk : k ∈ L.active) {x : ℕ} (hx : L.Touch k x) : C.point k ∈ nbr Y E x := by
  obtain ⟨hl,hr⟩ := mem_inter.mp (C.common k hk)
  exact hx.elim (fun h => h ▸ hl) (fun h => h ▸ hr)

theorem inY {k : Site P} (hk : k ∈ L.active) : C.point k ∈ Y :=
  (mem_nbr.mp (mem_inter.mp (C.common k hk)).1).1

theorem join_edge {p : ↥P} {i x : ℕ} (hk : (p,i) ∈ L.active) (hx : L.Touch (p,i) x) :
    s(x,C.point (p,i)) ∈ C.route p := C.mem_route.mpr
    ⟨(mem_nbr.mp (C.at_terminal hk hx)).2,.inr ⟨i,hk,x,hx,rfl⟩⟩

theorem link_edge (hF : F ⊆ E) (p : ↥P) {i : ℕ} (hi : i < (T p).n) :
    s(L.left p i,L.right p i) ∈ C.route p := C.mem_route.mpr
    ⟨hF (L.allowed _ _ hi),.inl ⟨i,hi,rfl⟩⟩

/-- The joins and the oriented links concatenate from the last core vertex
back to the first. An equal-terminal join takes no edges. -/
theorem reach (hF : F ⊆ E) (p : ↥P) : Reach (C.route p) (stop p.val) (start p.val) := by
  have join (i : ℕ) (hi : i ≤ (T p).n) : Reach (C.route p) (L.enter (p,i)) (L.leave (p,i)) := by
    by_cases h : L.enter (p,i) = L.leave (p,i)
    · rw [h]
    · have hk := L.mem_active.mpr ⟨hi,h⟩
      have h₁ := C.join_edge hk (Or.inl rfl)
      have h₂ := C.join_edge hk (Or.inr rfl)
      exact (Relation.ReflTransGen.single h₁).tail (Sym2.eq_swap ▸ h₂)
  have chain (i : ℕ) (hi : i ≤ (T p).n) : Reach (C.route p) (stop p.val) (L.leave (p,i)) := by
    induction i with
    | zero => exact join 0 hi
    | succ i ih =>
      have hb : i < (T p).n := hi
      have link : s(L.leave (p,i),L.enter (p,i+1)) ∈ C.route p := by
        simpa [enter,leave,hb.ne] using C.link_edge hF p hb
      exact ((ih hb.le).tail link).trans (join _ hi)
  simpa [leave] using chain (T p).n le_rfl

section Protected
variable {V H : Finset ℕ} {t : ℕ} {K : Clusters V H E t} {R : Reserve V K.X E K.g t}
variable {T : Family P K.g K.I} {L : Links T R.F} (C : Centers L K.Y E)

theorem protect (hX : K.X ⊆ V) (pack : PathPack R.A (ind R.A E) P) {p : ↥P} {x y : ℕ}
    (he : s(x,y) ∈ C.route p) (hx : x ∈ R.A) : Ends x p.val ∧ y ∉ R.A := by
  rcases (C.mem_route.mp he).2 with ⟨i,hi,eqn⟩ | ⟨i,hi,z,hz,eqn⟩
  · have hf : s(x,y) ∈ R.F := eqn ▸ L.allowed p i hi
    exact ((mem_sdiff.mp (mem_ind.mp (R.Fsub hf)).2.1).2 hx).elim
  · have hout : C.point (p,i) ∉ R.A := fun h => disjoint_left.mp K.sep (R.Asub h) (C.inY hi)
    rcases Sym2.eq_iff.mp eqn with ⟨rfl,rfl⟩ | ⟨h,_⟩
    · exact ⟨L.end_of_core hX pack (L.mem_active.mp hi).1 hz hx,hout⟩
    · exact (hout (h ▸ hx)).elim

theorem avoid_core (hX : K.X ⊆ V) (pack : PathPack R.A (ind R.A E) P) (p : ↥P) :
    Disjoint (C.route p) (ind R.A E) := by
  rw [disjoint_left]; intro e he hA
  induction e using Sym2.ind with
  | _ x y => exact (C.protect hX pack he (mem_ind.mp hA).2.1).2 (mem_ind.mp hA).2.2

/-- Any edge of a route determines the core path to which it was assigned. -/
theorem unique (hX : K.X ⊆ V) (pack : PathPack R.A (ind R.A E) P) {p q : ↥P} {e : Sym2 ℕ}
    (hp : e ∈ C.route p) (hq : e ∈ C.route q) : p = q := by
  have different {p : ↥P} {i : ℕ} (hi : i < (T p).n) {k : Site P} (hk : k ∈ L.active) (x : ℕ) :
      s(L.left p i,L.right p i) ≠ s(x,C.point k) := by
    obtain ⟨_,hl,hr⟩ := mem_ind.mp (R.Fsub (L.allowed _ _ hi))
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_,he⟩ | ⟨he,_⟩
    · exact disjoint_left.mp K.sep (mem_sdiff.mp hr).1 (he ▸ C.inY hk)
    · exact disjoint_left.mp K.sep (mem_sdiff.mp hl).1 (he ▸ C.inY hk)
  rcases (C.mem_route.mp hp).2 with ⟨i,hi,rfl⟩ | ⟨i,hi,x,hx,rfl⟩
  · rcases (C.mem_route.mp hq).2 with ⟨j,hj,he⟩ | ⟨j,hj,z,_,he⟩
    · exact L.unique hi hj he
    · exact (different hi hj z he).elim
  · rcases (C.mem_route.mp hq).2 with ⟨j,hj,he⟩ | ⟨j,hj,z,hz,he⟩
    · exact (different hj hi x he.symm).elim
    · rcases Sym2.eq_iff.mp he with ⟨rfl,hy⟩ | ⟨hxy,_⟩
      · by_contra hn
        exact C.apart _ hi _ hj (fun h => hn (congrArg Prod.fst h)) (.inr ⟨_,hx,hz⟩) hy
      · exact (disjoint_left.mp K.sep (L.inX hX pack (L.mem_active.mp hi).1 hx) (hxy ▸ C.inY hj)).elim

end Protected
end EG184.RT.Centers
