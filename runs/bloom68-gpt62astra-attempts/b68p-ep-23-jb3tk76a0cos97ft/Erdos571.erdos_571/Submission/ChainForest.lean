import Submission.ChainCaps

/-!
# The two actual residual forests of a powered word

All graphs here are finite. A residual edge is either an edge to the shared
guard or lies on a pendant stub. `residual_acyclic` proves this on the
*powered* vertex type, using a unique downhill neighbour; sharing a guard
or ordinary end among all slices does not create an unaccounted cycle.
-/
namespace E571.Chain
open SimpleGraph Finset Piece Erdos571Clean

private theorem acyclic_of_down {V A : Type*} (G : SimpleGraph V) (height : V → ℕ)
    (key : V → A) (inj : Function.Injective key) (parent : A → A)
    (down : ∀ v w, G.Adj v w → height w ≤ height v → parent (key v) = key w) : G.IsAcyclic := by
  classical
  apply isAcyclic_iff_free_cycleGraph.mpr
  rintro n hn ⟨f⟩
  obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
  obtain ⟨v,_,hv⟩ := (univ (α := Fin (n+3))).exists_max_image (height ∘ f) ⟨0,mem_univ _⟩
  have small : ((cycleGraph (n+3)).neighborFinset v).card ≤ 1 := by
    apply card_le_one.mpr; intro x hx y hy
    have hh (z : Fin (n+3)) (hz : z ∈ (cycleGraph (n+3)).neighborFinset v) : parent (key (f v)) = key (f z) :=
      down _ _ (f.toHom.map_adj (((cycleGraph _).mem_neighborFinset _ _).mp hz)) (hv z (mem_univ _))
    exact f.injective (inj ((hh x hx).symm.trans (hh y hy)))
  rw [card_neighborFinset_eq_degree,cycleGraph_degree_three_le] at small; omega

namespace Layout
variable {k : ℕ} (L : Layout k)

private def height : Role → ℕ
  | .guard _ => 0
  | .core _ => 1
  | .link i d => 1 + if L.near i then k-d else d
  | .arm i _ d => if d = k then 1 else 1 + if L.near i then k-d else d

private def parent {t : ℕ} (p : Name t) : Name t :=
  match p with
  | (_, .core i) => (none,.guard i)
  | (some z, .link i d) => stamp (Permanent k) z ((Strand.link i).point k (if L.near i then d+1 else d-1))
  | (some z, .arm i a d) => stamp (Permanent k) z ((Strand.arm i a).point k (if L.near i then d+1 else d-1))
  | _ => p

private theorem height_forward {s : Strand} (hl : Long s) (hn : L.near s.index) {d : ℕ} (hd : 0 < d) (_hd' : d ≤ k) :
    L.height (s.point k d) = 1 + (k-d) := by
  cases s <;> simp only [Long,Strand.index] at hl hn <;>
    by_cases he : d = k <;> simp_all [Strand.point,hd.ne',height,show k ≠ 0 by have := L.hk; omega]

private theorem height_backward {s : Strand} (hl : Long s) (hn : ¬ L.near s.index) {d : ℕ} (hd : d < k) :
    L.height (s.point k d) = 1 + d := by
  cases s <;> simp only [Long,Strand.index] at hl hn <;>
    by_cases he : d = 0 <;> simp_all [Strand.point,hd.ne,height]

private theorem parent_inner {t : ℕ} (z : Fin t) {s : Strand} (hl : Long s) {d : ℕ} (hd : 0 < d) (he : d < k) :
    L.parent (stamp (Permanent k) z (s.point k d)) =
      stamp (Permanent k) z (s.point k (if L.near s.index then d+1 else d-1)) := by
  cases s <;> simp only [Long] at hl <;> simp [Strand.point,hd.ne',he.ne,Permanent,stamp,parent] <;> exact ⟨rfl,rfl⟩

private theorem downhill_step {t : ℕ} (z : Fin t) {s : Strand} {d : ℕ} (keep : L.Keep s d) (hd : d < s.len k) :
    let x := stamp (Permanent k) z (s.point k d); let y := stamp (Permanent k) z (s.point k (d+1))
    (L.height y.2 < L.height x.2 ∧ L.parent x = y) ∨ (L.height x.2 < L.height y.2 ∧ L.parent y = x) := by
  dsimp only [stamp_snd]
  by_cases hl : Long s
  · rw [long_len hl] at hd
    obtain ⟨_,hm⟩ := keep.resolve_left (not_not_intro hl)
    by_cases hn : L.near s.index
    · rw [if_pos hn] at hm; left
      rw [L.height_forward hl hn (by omega : 0 < d) hd.le,L.height_forward hl hn (by omega : 0 < d+1) hd,
        L.parent_inner z hl (by omega) hd,if_pos hn]; exact ⟨by omega,rfl⟩
    · rw [if_neg hn] at hm; right
      rw [L.height_backward hl hn hd,L.height_backward hl hn (by omega : d+1 < k),
        L.parent_inner z hl (by omega : 0 < d+1) (by omega),if_neg hn,Nat.add_sub_cancel]; exact ⟨by omega,rfl⟩
  · cases s with
    | guard i => have hz : d = 0 := by simpa using hd
                 subst d; left; simp [Strand.point,stamp,parent,height,Permanent]
    | link i => exact (hl trivial).elim
    | arm i j => exact (hl trivial).elim

variable {S : Piece} {t : ℕ}
abbrev U (S : Piece) (k t : ℕ) := RootPowerVertex (S.roots k (Permanent k)) t

/-- A directed, retained edge of a specified slice. -/
def Arc (S : Piece) (x y : Name t) := ∃ (i : Fin t) (s : Strand), s ∈ S ∧ ∃ d < s.len k,
  L.Keep s d ∧ stamp (Permanent k) i (s.point k d) = x ∧ stamp (Permanent k) i (s.point k (d+1)) = y

private theorem Arc.depth {L : Layout k} {x y : Name t} (ha : L.Arc S x y) : y.2.depth k = x.2.depth k + 1 := by
  obtain ⟨_,s,hs,d,hd,_,rfl,rfl⟩ := ha; simp only [stamp_snd,depth_point hd,depth_point hd.le,Nat.add_assoc]

def residual (S : Piece) (t : ℕ) : SimpleGraph (U S k t) where
  Adj x y := L.Arc S (name x) (name y) ∨ L.Arc S (name y) (name x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> have := h.depth <;> omega⟩

theorem residual_le : L.residual S t ≤ S.Power k (Permanent k) t := by
  have step {x y : U S k t} (a : L.Arc S (name x) (name y)) : (S.Power k (Permanent k) t).Adj x y := by
    obtain ⟨i,s,hs,d,hd,hm,h₁,h₂⟩ := a
    exact ⟨i,pos s hs d hd.le,pos s hs (d+1) hd,adj_pos hs hd,name_injective ((name_slice ..).trans h₁),
      name_injective ((name_slice ..).trans h₂)⟩
  rintro x y (h|h); exacts [step h,(step h).symm]

/-- Global acyclicity before splitting into the two forest classes. -/
theorem residual_acyclic : (L.residual S t).IsAcyclic := by
  apply acyclic_of_down _ (fun v => L.height (name v).2) name name_injective L.parent
  rintro x y (h|h) he <;> obtain ⟨z,s,hs,d,hd,hm,hx,hy⟩ := h <;>
    have hh := L.downhill_step z hm hd <;> dsimp only at hh <;> rw [hx,hy] at hh <;> rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    first | exact h₂ | exact (Nat.not_lt_of_ge he h₁).elim

theorem residual_group {x y : U S k t} (ha : (L.residual S t).Adj x y) : L.group (name x).2 = L.group (name y).2 := by
  rcases ha with ⟨i,s,hs,d,hd,hm,hx,hy⟩|⟨i,s,hs,d,hd,hm,hy,hx⟩ <;> rw [← hx,← hy]
  · exact L.kept_group hm hd
  · exact (L.kept_group hm hd).symm

theorem residual_end_not_middle {x y : U S k t} (ha : (L.residual S t).Adj x y) : ¬ L.Middle (name x).2 := by
  rcases ha with ⟨i,s,hs,d,hd,hm,hx,_⟩|⟨i,s,hs,d,hd,hm,_,hx⟩ <;> rw [← hx]
  · exact (L.kept_not_middle hm hd).1
  · exact (L.kept_not_middle hm hd).2

/-- The two finite forests, including isolated end roles but *not* deleted
cap middles. Their end roles are the vertices prescribed to `L.seen`. -/
noncomputable def forestVerts (S : Piece) (t : ℕ) (b : Bool) : Finset (U S k t) := open Classical in
  univ.filter fun v => ¬ L.Middle (name v).2 ∧ L.group (name v).2 = b
abbrev forest (S : Piece) (t : ℕ) (b : Bool) := (L.residual S t).induce (L.forestVerts S t b : Set _)

theorem forest_acyclic (b : Bool) : (L.forest S t b).IsAcyclic := L.residual_acyclic.induce _

theorem forest_partition (v : U S k t) : v ∈ L.forestVerts S t false ∨ v ∈ L.forestVerts S t true ↔ ¬ L.Middle (name v).2 := by
  classical
  unfold forestVerts; simp only [mem_filter,mem_univ,true_and]
  cases L.group (name v).2 <;> simp

theorem forests_disjoint : Disjoint (L.forestVerts S t false) (L.forestVerts S t true) := by
  classical
  rw [Finset.disjoint_left]; intro v hv hw
  exact Bool.false_ne_true (((mem_filter.mp hv).2.2).symm.trans (mem_filter.mp hw).2.2)

/-- There are no other deleted vertices: every live middle is the middle of a
specific cap. `middle_unique` makes the cap and its slice unique. -/
theorem middle_iff (v : U S k t) : L.Middle (name v).2 ↔
    ∃ (i : Fin t) (s : Strand), s ∈ S ∧ ∃ a, L.Cap s a ∧ stamp (Permanent k) i (s.point k (a+1)) = name v := by
  constructor
  · intro hm; have live := name_live v
    obtain ⟨s,hs,d,hd,he⟩ := mem_verts.mp live.1
    have hm' := he.symm ▸ hm
    change L.Middle (s.point k d) at hm'
    have hl : Long s := by
      cases s with
      | guard j => change d ≤ 1 at hd; interval_cases d <;> contradiction
      | link j => trivial
      | arm j b => trivial
    obtain ⟨pos,lt,hh⟩ := (L.middle_point hl d).mp hm'
    have hk := L.hk
    have cap : L.Cap s (d-1) := by
      refine ⟨hl,by omega,?_⟩; split_ifs at * <;> omega
    have tag : (name v).1 ≠ none := fun h => L.mid_private hm (live.2.mp h)
    cases eqn : (name v).1 with
    | none => contradiction
    | some i =>
      refine ⟨i,s,hs,d-1,cap,?_⟩; rw [show d-1+1 = d by omega,he]
      exact Prod.ext (by simp only [stamp,if_neg (L.mid_private hm),eqn]) rfl
  · rintro ⟨i,s,hs,a,h,he⟩; rw [← he]; exact (L.cap_middle h).1

theorem retained_in_one_forest {x y : U S k t} (h : (L.residual S t).Adj x y) :
    ∃ b, x ∈ L.forestVerts S t b ∧ y ∈ L.forestVerts S t b := by
  classical
  refine ⟨L.group (name x).2,mem_filter.mpr ⟨mem_univ _,L.residual_end_not_middle h,rfl⟩,
    mem_filter.mpr ⟨mem_univ _,L.residual_end_not_middle h.symm,(L.residual_group h).symm⟩⟩

/-- Edges supplied by the forest embeddings and the requested two-paths
suffice, with no constraint on nonedges. This builds the ordinary power. -/
theorem build {V : Type*} {G : SimpleGraph V} (f : Name t → V) (clean : Set.InjOn f {p | Live S k (Permanent k) p})
    (kept : ∀ x y : U S k t, (L.residual S t).Adj x y → G.Adj (f (name x)) (f (name y)))
    (caps : ∀ (i : Fin t) (s : Strand), s ∈ S → ∀ a, L.Cap s a →
      let p := fun d => f (stamp (Permanent k) i (s.point k d)); G.Adj (p a) (p (a+1)) ∧ G.Adj (p (a+1)) (p (a+2))) :
    S.Power k (Permanent k) t ⊑ G := by
  suffices f' : Placement G S k (Permanent k) t from ⟨f'.toCopy⟩
  refine ⟨f,clean,?_⟩
  intro i s hs d hd
  rcases L.split_step hd with hm|⟨a,hc,he⟩
  · let x := rootSlice (S.roots k (Permanent k)) i (pos s hs d hd.le)
    let y := rootSlice (S.roots k (Permanent k)) i (pos s hs (d+1) hd)
    have ha : (L.residual S t).Adj x y := Or.inl ⟨i,s,hs,d,hd,hm,(name_slice (r := Permanent k) i (pos s hs d hd.le)).symm,
      (name_slice (r := Permanent k) i (pos s hs (d+1) hd)).symm⟩
    simpa only [x,y,name_slice,pos] using kept x y ha
  · rcases he with he|he <;> rw [he]; exacts [(caps i s hs a hc).1,(caps i s hs a hc).2]

end Layout
end E571.Chain
