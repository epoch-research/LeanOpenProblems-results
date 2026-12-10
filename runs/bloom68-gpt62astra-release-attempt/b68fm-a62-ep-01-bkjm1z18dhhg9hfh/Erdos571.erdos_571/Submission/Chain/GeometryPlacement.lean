import Submission.Chain.GeometryCard

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Positioned subpaths, including reversal and the path from a short pin
through its site to a given nonsite private vertex. -/
namespace SC
open Finset
open scoped Classical
noncomputable section

/-- An injectively positioned path; edge storage can be in either direction. -/
structure PathPlacement (P : Form) (d : ℕ) (v : ℕ → ℕ) : Prop where
  injOn : Set.InjOn v ↑(pathForm d).verts
  mem : ∀ j ≤ d, v j ∈ P.verts
  join : ∀ j < d, P.Join (v j) (v (j+1))

namespace PathPlacement
variable {P : Form} {d : ℕ} {v : ℕ → ℕ}

theorem side (p : PathPlacement P d v) (valid : P.Valid) {j} (hj : j≤d) :
    P.side (v j) = xor ((pathForm d).side j) (P.side (v 0)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : P.side (v (j+1)) ≠ P.side (v j) := by
      rcases p.join j hj with he|he
      · exact Ne.symm ((valid.2 _ he).2.2)
      · exact ((valid.2 _ he).2.2)
    have ht : (pathForm d).side (j+1) ≠ (pathForm d).side j := Ne.symm (parity_succ_ne _)
    rw [Bool.eq_not_of_ne he,ih (by omega),Bool.eq_not_of_ne ht,Bool.not_xor]

theorem fits (p : PathPlacement P d v) (valid : P.Valid) {H : Host} {o f} (hf : P.Fits H o f) :
    (pathForm d).Fits H (xor (P.side (v 0)) o) (f ∘ v) := by
  constructor
  · exact hf.1.comp p.injOn (fun j hj ↦ p.mem j (mem_path_verts.mp hj))
  constructor
  · intro j hj; have ht := mem_path_verts.mp hj
    obtain ⟨hv,hs⟩ := hf.2.1 _ (p.mem _ ht)
    exact ⟨hv,by simp only [Function.comp_apply,hs,p.side valid ht,Bool.xor_assoc]⟩
  · rintro ⟨x,y⟩ he; obtain ⟨hx,rfl⟩ := mem_path_edges.mp he
    rcases p.join x hx with h|h
    · exact hf.2.2 _ h
    · exact Or.symm (hf.2.2 _ h)

theorem segment (p : PathPlacement P d v) {s n} (hn : s+n ≤ d) :
    PathPlacement P n (fun j ↦ v (s+j)) where
  injOn := by
    intro x hx y hy he; have hx' := mem_path_verts.mp hx; have hy' := mem_path_verts.mp hy
    have := p.injOn (mem_path_verts.mpr (by omega : s+x≤d)) (mem_path_verts.mpr (by omega : s+y≤d)) he
    omega
  mem := fun j hj ↦ p.mem _ (by omega)
  join := fun j hj ↦ p.join _ (by omega)

theorem reverse (p : PathPlacement P d v) : PathPlacement P d (fun j ↦ v (d-j)) where
  injOn := by
    intro x hx y hy he; have hx' := mem_path_verts.mp hx; have hy' := mem_path_verts.mp hy
    have := p.injOn (mem_path_verts.mpr (Nat.sub_le d x)) (mem_path_verts.mpr (Nat.sub_le d y)) he
    omega
  mem := fun j _ ↦ p.mem _ (Nat.sub_le ..)
  join := by
    intro j hj; have hr : d-j = (d-(j+1))+1 := by omega
    rw [hr]; exact Or.symm (p.join _ (by omega))

/-- Extend the path by a new first vertex (used for a short pin). -/
def cons (x : ℕ) (v : ℕ → ℕ) : ℕ → ℕ | 0 => x | j+1 => v j

theorem prepend (p : PathPlacement P d v) {x} (hx : x∈P.verts) (he : P.Join x (v 0))
    (fresh : ∀ j ≤ d, v j ≠ x) : PathPlacement P (d+1) (cons x v) where
  injOn := by
    intro a ha b hb hab; have ha' := mem_path_verts.mp ha; have hb' := mem_path_verts.mp hb
    cases a with
    | zero => cases b with
      | zero => rfl
      | succ b => exact (fresh b (by omega) hab.symm).elim
    | succ a => cases b with
      | zero => exact (fresh a (by omega) hab).elim
      | succ b => exact congrArg Nat.succ (p.injOn (mem_path_verts.mpr (by omega : a≤d))
          (mem_path_verts.mpr (by omega : b≤d)) hab)
  mem := by rintro (_|j) hj; exact hx; exact p.mem j (by omega)
  join := by rintro (_|j) hj; exact he; exact p.join j (by omega)
end PathPlacement

variable {k l h : ℕ} {m : ℕ → ℕ} {bl br : Bool}
local notation "G" => guard k m l h bl br
local notation "S" => roleSites l h
local notation "J" => railIdx l h bl br

theorem leg_placement {i a} (hi : i∈S) (ha : a < m i) : PathPlacement (G) k (leg i a) :=
  ⟨(leg_injective i a).injOn,fun _ hj ↦ leg_mem_guard_verts hi ha hj,
    fun _ hj ↦ Or.inl (legEdge_mem_guard_iff.mpr ⟨hi,ha,hj⟩)⟩
theorem rail_placement {i} (hi : i∈J) : PathPlacement (G) k (rail k i) :=
  ⟨(rail_injective k i).injOn,fun _ hj ↦ rail_mem_guard_verts hi hj,
    fun _ hj ↦ Or.inl (railEdge_mem_guard_iff.mpr ⟨hi,hj⟩)⟩

theorem legEdges_ssubset_guard {i a} (hi : i∈S) (ha : a < m i) : legEdges k i a ⊂ (G).edges := by
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨pinEdge i,pinEdge_mem_guard_iff.mpr hi,by simp [legEdges]⟩
  · intro e he; obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact legEdge_mem_guard_iff.mpr ⟨hi,ha,mem_range.mp hj⟩

theorem railEdges_ssubset_guard {t i} (ht : t∈S) (hi : i∈J) : railEdges k i ⊂ (G).edges := by
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨pinEdge t,pinEdge_mem_guard_iff.mpr ht,by simp [railEdges]⟩
  · intro e he; obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact railEdge_mem_guard_iff.mpr ⟨hi,mem_range.mp hj⟩

/-- At a nonsite private pin `x`, expose the incident site at position 1 of a
proper short path. Both ends (the short root and `x`) are known to the decoder. -/
theorem guard_inner_pin_path {x} (hk : 2≤k) (hh : 0<h) (hl : bl=true → 0<l) (hx : x∈(G).inner)
    (hn : ∀ i ∈ S, x≠site i) : ∃ i ∈ S, ∃ d, 2≤d ∧ d≤k ∧ d<(G).edges.card ∧
      ∃ v : ℕ → ℕ, PathPlacement (G) d v ∧ v 0 = pin i ∧ v 1 = site i ∧ v d = x := by
  rcases (mem_guard_inner_iff (by omega) hh hl).mp hx with ⟨i,hi,rfl⟩|⟨i,hi,a,ha,j,hp,hj,rfl⟩|⟨i,hi,j,hp,hj,rfl⟩
  · exact (hn i hi rfl).elim
  · have hc := card_lt_card (legEdges_ssubset_guard (k:=k) (bl:=bl) (br:=br) hi ha)
    rw [legEdges_card] at hc
    have p := (leg_placement (k:=k) (bl:=bl) (br:=br) hi ha).segment (s:=0) (n:=j) (by omega)
    refine ⟨i,hi,j+1,by omega,by omega,by omega,_,p.prepend (pin_mem_guard_verts_iff.mpr hi)
      (.inr (pinEdge_mem_guard_iff.mpr hi)) (fun t _ ↦ leg_ne_pin _ _ _ _),rfl,rfl,?_⟩
    simp [PathPlacement.cons,leg_of_pos hp]
  · rcases mem_railIdx_incident hh hl hi with ht|ht
    · have hc := card_lt_card (railEdges_ssubset_guard (k:=k) (m:=m) ht hi); rw [railEdges_card] at hc
      have p := (rail_placement (k:=k) (m:=m) hi).segment (s:=0) (n:=j) (by omega)
      refine ⟨i,ht,j+1,by omega,by omega,by omega,_,p.prepend (pin_mem_guard_verts_iff.mpr ht)
        (.inr (pinEdge_mem_guard_iff.mpr ht)) (fun t _ ↦ rail_ne_pin _ _ _ _),rfl,rfl,?_⟩
      simp [PathPlacement.cons,rail_internal hp hj]
    · have hc := card_lt_card (railEdges_ssubset_guard (k:=k) (m:=m) ht hi); rw [railEdges_card] at hc
      have p := (rail_placement (k:=k) (m:=m) hi).reverse.segment (s:=0) (n:=k-j) (by omega)
      have hk' : 0<k := by omega
      have q : (G).Join (pin (i+1)) (rail k i (k-(0+0))) := by
        rw [Nat.add_zero,Nat.sub_zero,rail_end hk']; exact .inr (pinEdge_mem_guard_iff.mpr ht)
      refine ⟨i+1,ht,k-j+1,by omega,by omega,by omega,_,p.prepend (pin_mem_guard_verts_iff.mpr ht)
        q (fun t _ ↦ rail_ne_pin _ _ _ _),rfl,?_,?_⟩
      · simp [PathPlacement.cons,rail_end hk']
      · simp [PathPlacement.cons,show k-(k-j)=j by omega,rail_internal hp hj]

end
end SC
