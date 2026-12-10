import Submission.Chain.Geometry

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Role projections for the interval transfer. An inactive flank is the
empty complementary chain, not a guide with an extra root. -/
namespace SC.Guards
open Finset
open scoped Classical
noncomputable section

structure Flank where
  P : Form
  on : Bool
  sock : ℕ
  pin : ℕ
  par : ℕ

def Flank.cut (F : Flank) : Finset ℕ := if F.on then {F.sock} else ∅
@[simp] lemma Flank.mem_cut {F : Flank} {x : ℕ} : x∈F.cut ↔ F.on=true ∧ x=F.sock := by
  by_cases h : F.on=true <;> simp [Flank.cut,h]

structure Flank.Law (F : Flank) (Q : Form) : Prop where
  valid : F.P.Valid
  vacant : F.on=false → F.P.verts=∅
  socket : F.on=true → F.sock∈F.P.inner
  root : F.on=true → F.pin∈F.P.roots
  edge : F.on=true → F.P.Join F.pin F.sock
  conn : F.on=true → F.P.Conn
  boundary : F.on=true → F.sock∈Q.roots
  parent : F.on=true → F.par∈Q.inner
  adj : F.on=true → Q.Join F.par F.sock
  color : F.on=true → Q.side F.par=F.P.side F.pin
  meet : ∀ x∈Q.verts, x∈F.P.verts → x∈F.cut

def tips (Q : Form) (L R : Flank) := Q.roots \ (L.cut ∪ R.cut)

structure Layout (T Q : Form) (L R : Flank) : Prop where
  left : L.Law Q
  right : R.Law Q
  sep : Disjoint L.P.verts R.P.verts
  sockets : L.sock≠R.sock
  parents : L.on=true → R.on=true → L.par≠R.par
  verts : T.verts = L.P.verts ∪ Q.verts ∪ R.P.verts
  edges : T.edges = L.P.edges ∪ Q.edges ∪ R.P.edges
  roots : T.roots = L.P.roots ∪ tips Q L R ∪ R.P.roots
  colors : T.side=L.P.side ∧ T.side=Q.side ∧ T.side=R.P.side

variable (k : ℕ) (m : ℕ → ℕ) (a b l h : ℕ)
def leftFlank : Flank := ⟨chain k m a (l-a),decide (a<l),site (l-1),pin (l-1),link (l-1) 1⟩
def rightFlank : Flank := ⟨chain k m (l+h) (a+b-(l+h)),decide (l+h<a+b),site (l+h),pin (l+h),link (l+h-1) (k-1)⟩
variable {k m a b l h}
local notation "L" => leftFlank k m a l
local notation "R" => rightFlank k m a b l h
local notation "Q" => intGuard k m a b l h
local notation "T" => chain k m a b

private lemma chain_valid_any {s t : ℕ} (hk : 2≤k) : (chain k m s t).Valid := by
  cases t with
  | zero => simp [Form.Valid,guard,roleSites,railIdx]
  | succ t => exact (chain_tree hk (by omega)).1

private lemma left_law (hk : 2≤k) (w : Within a b l h) : (L).Law Q := by
  have ⟨ha,hh,hb⟩ := w
  have pos (u : (L).on=true) : a<l := of_decide_eq_true u
  have here (u : (L).on=true) : l-1∈roleSites a (l-a) := mem_roleSites.mpr (by have := pos u; omega)
  refine ⟨chain_valid_any hk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro off; have := of_decide_eq_false off; simp [leftFlank,show l-a=0 by omega,guard,roleSites,railIdx]
  · intro u; exact (site_mem_guard_inner_iff (by omega) (by have := pos u; omega) (by simp)).mpr (here u)
  · exact fun u ↦ pin_mem_guard_roots_iff.mpr (here u)
  · exact fun u ↦ .inr (pinEdge_mem_guard_iff.mpr (here u))
  · exact fun u ↦ (chain_tree hk (by have := pos u; omega)).2.1
  · exact fun u ↦ (site_mem_guard_roots_iff (by omega)).mpr (.inl ⟨u,rfl⟩)
  · exact guard_left_parent_inner hk
  · intro u; exact ((guard_join_left_socket_iff hk (w.left_pos u) hh u).mpr rfl).symm
  · exact fun _ ↦ left_parent_side k (l-1)
  · intro x hq hx; have he := mem_inter.mpr ⟨hq,hx⟩; change x∈(Q).verts ∩ (chain k m a (l-a)).verts at he
    rw [intGuard_inter_left_verts w (by omega)] at he; simpa only [Flank.cut,leftFlank,rightFlank,decide_eq_true_eq] using he

private lemma right_law (hk : 2≤k) (w : Within a b l h) : (R).Law Q := by
  have ⟨ha,hh,hb⟩ := w
  have pos (u : (R).on=true) : l+h<a+b := of_decide_eq_true u
  have here (u : (R).on=true) : l+h∈roleSites (l+h) (a+b-(l+h)) := mem_roleSites.mpr (by have := pos u; omega)
  refine ⟨chain_valid_any hk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro off; have := of_decide_eq_false off; simp [rightFlank,show a+b-(l+h)=0 by omega,guard,roleSites,railIdx]
  · intro u; exact (site_mem_guard_inner_iff (by omega) (by have := pos u; omega) (by simp)).mpr (here u)
  · exact fun u ↦ pin_mem_guard_roots_iff.mpr (here u)
  · exact fun u ↦ .inr (pinEdge_mem_guard_iff.mpr (here u))
  · exact fun u ↦ (chain_tree hk (by have := pos u; omega)).2.1
  · exact fun u ↦ (site_mem_guard_roots_iff (by omega)).mpr (.inr ⟨u,rfl⟩)
  · exact guard_right_parent_inner hk
  · intro u; exact ((guard_join_right_socket_iff hk hh w.left_pos u).mpr rfl).symm
  · intro _; change chainSide k (link (l+h-1) (k-1))=chainSide k (pin (l+h)); simpa only [show l+h-1+1=l+h by omega] using right_parent_side (k:=k) (by omega) (l+h-1)
  · intro x hq hx; have he := mem_inter.mpr ⟨hq,hx⟩; change x∈(Q).verts ∩ (chain k m (l+h) (a+b-(l+h))).verts at he
    rw [intGuard_inter_right_verts w (by omega)] at he; simpa only [Flank.cut,leftFlank,rightFlank,decide_eq_true_eq] using he

theorem interval_layout (hk : 2≤k) (w : Within a b l h) : Layout T Q L R := by
  have hh := w.2.1
  refine ⟨left_law hk w,right_law hk w,intGuard_complements_disjoint w,?_,?_,intGuard_glue_verts w,intGuard_glue_edges w,?_,rfl,rfl,rfl⟩
  · change site (l-1) ≠ site (l+h); simp only [ne_eq,site_eq_site]; omega
  · exact fun u _ ↦ guard_boundary_parents_ne k (w.left_pos u) hh
  · rw [intGuard_glue_roots w (by omega)]; suffices tips Q L R = (chain k m l h).roots by rw [this]; rfl
    ext x; simp only [tips,mem_sdiff,mem_union,Flank.mem_cut,leftFlank,rightFlank,decide_eq_true_eq]
    rw [mem_guard_roots_raw,mem_guard_roots_raw]; simp only [decide_eq_true_eq,Bool.false_eq_true,false_and,or_false]
    constructor
    · rintro ⟨hx,hno⟩; rcases hx with h|h|⟨on,ex⟩|⟨on,ex⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (hno (.inl ⟨on,ex.symm⟩)).elim
      · exact (hno (.inr ⟨on,ex.symm⟩)).elim
    · intro hx; refine ⟨hx.elim Or.inl (fun h ↦ .inr (.inl h)),?_⟩
      rintro (⟨_,rfl⟩|⟨_,rfl⟩) <;> rcases hx with ⟨i,_,e⟩|⟨i,_,j,_,e⟩
      all_goals first | exact pin_ne_site _ _ e | rw [leg_of_pos (show 0<k by omega)] at e; exact arm_ne_site _ _ _ _ e

end
end SC.Guards
