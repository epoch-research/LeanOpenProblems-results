import Submission.Chain.DecodeBase

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Deleting extensions of rare ample positioned trees. The finite catalogue may
contain the same form in many different positions or orientations. -/
namespace SC.Decode
open Finset Filter TreeCount
open scoped Classical
noncomputable section

/-- A typed tree occurrence, including its placement in the ambient roles. -/
structure Piece (T : Form) (o : Bool) where
  Q : Form
  typ : Bool
  pos : Lab
  tree : Q.Tree
  inj : Set.InjOn pos ↑Q.verts
  mem : ∀ x∈Q.verts, pos x∈T.verts
  fits : ∀ {H f}, T.Fits H o f → Q.Fits H typ (f ∘ pos)

namespace Piece
variable {T : Form} {o : Bool} (p : Piece T o)

def bad (H : Host) (M : ℕ) := (rows T H o).filter fun f ↦ Ample p.Q H p.typ M (f ∘ p.pos)

theorem edges_le (tree : T.Tree) : p.Q.edges.card ≤ T.edges.card := by
  have sub : p.Q.verts.image p.pos ⊆ T.verts := image_subset_iff.mpr p.mem
  have h := card_le_card sub; rw [card_image_of_injOn p.inj,← p.tree.2.2,← tree.2.2] at h; omega

/-- Charge to the canonical subrow, pinning the *image* of the position map in `T`. -/
theorem extension_count {H : Host} {D : ℕ} (tree : T.Tree) (deg : ∀ x, (H.nb x).card≤D) (M : ℕ) :
    (p.bad H M).card ≤ (amps p.Q H p.typ M).card * D^(T.edges.card-p.Q.edges.card) := by
  let key (f : Lab) := restrict p.Q.verts (f ∘ p.pos)
  let S := p.Q.verts.image p.pos
  have sub : S ⊆ T.verts := image_subset_iff.mpr p.mem
  have eq : T.verts.card-S.card = T.edges.card-p.Q.edges.card := by
    dsimp [S]; rw [card_image_of_injOn p.inj,← p.tree.2.2,← tree.2.2]; omega
  apply fiber_upper _ key _
  · intro f hf; obtain ⟨hr,ha⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨restrict_row p.tree.1 (p.fits (row_fits hr)),
      (ample_congr (fun x hx ↦ (restrict_at (p.tree.1.1 hx) _).symm)).mp ha⟩
  · intro g _; let F := (p.bad H M).filter (fun f ↦ key f=g)
    by_cases ne : F.Nonempty
    case neg => change F.card≤_; simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨f₀,h₀⟩ := ne
    apply (card_le_card (t:=pinned T H o S f₀) ?_).trans
      (by simpa only [pinned,eq] using tree_ext_bound (o:=o) tree sub ((tree_nonempty p.tree).image p.pos) deg f₀)
    intro f hf; obtain ⟨hb,he⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨(mem_filter.mp hb).1,?_⟩
    intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have e : key f=key f₀ := he.trans (mem_filter.mp h₀).2.symm
    simpa only [key, restrict_at hj, Function.comp_apply] using congrFun e j
end Piece

variable {T : Form} {o : Bool} {ι : Type*} [Fintype ι]

def survivors (p : ι → Piece T o) (H : Host) (M : ℕ) := (rows T H o).filter fun f ↦
  ∀ s, ¬ Ample (p s).Q H (p s).typ M (f ∘ (p s).pos)

/-- A single host-independent cutoff removes at most `1/C` of the tree scale.
All slot counts, extension factors, and thresholds are chosen before the index `i`. -/
theorem negligible_extensions {W : World} {G : Seq} (tree : T.Tree) (bounded : W.Bounded G)
    (p : ι → Piece T o) (small : ∀ s, W.Negl G (p s).Q (p s).typ) (C : ℕ) :
    ∃ M, ∀ᶠ i in W.u.toFilter,
      C*((rows T (G i) o) \ survivors p (G i) M).card ≤ W.n i * W.d i^T.edges.card := by
  let N := Fintype.card ι
  let e := T.edges.card
  let c := C*N*(W.K+1)^e
  choose m hm using fun s ↦ small s c
  let M := ∑ s, m s
  have hM (s : ι) : m s≤M := single_le_sum (f:=m) (fun _ _ ↦ Nat.zero_le _) (mem_univ s)
  have all := Filter.eventually_all.mpr hm
  refine ⟨M,?_⟩; filter_upwards [all,bounded] with i hsmall bounds
  let H := G i; let d := W.d i; let n := W.n i
  have one (s) : C*N*((p s).bad H M).card ≤ n*d^e := by
    let q := (p s).Q.edges.card
    have leq : q≤e := (p s).edges_le tree
    have hK : W.K^(e-q) ≤ (W.K+1)^e := (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le ..))
    let A := amps (p s).Q H (p s).typ M
    have hA : c*A.card ≤ n*d^q := le_trans (Nat.mul_le_mul_left c (card_le_card (t:=amps (p s).Q H (p s).typ (m s))
      (fun f hf ↦ mem_filter.mpr ⟨(mem_filter.mp hf).1,ample_down (hM s) (mem_filter.mp hf).2⟩))) (hsmall s).le
    calc
      _ ≤ C*N*(A.card*(W.K*d)^(e-q)) := Nat.mul_le_mul_left _ ((p s).extension_count tree bounds.2 M)
      _ = (C*N*W.K^(e-q))*A.card*d^(e-q) := by rw [mul_pow]; ring
      _ ≤ c*A.card*d^(e-q) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK))
      _ ≤ (n*d^q)*d^(e-q) := Nat.mul_le_mul_right _ hA
      _ = _ := by rw [mul_assoc,← pow_add, Nat.add_sub_of_le leq]
  let dropped := (rows T H o) \ survivors p H M
  have cover : dropped ⊆ univ.biUnion (fun s ↦ (p s).bad H M) := by
    intro f hf; obtain ⟨hr,hn⟩ := mem_sdiff.mp hf
    simp only [survivors,mem_filter,hr,true_and,not_forall,not_not] at hn
    obtain ⟨s,hs⟩ := hn; exact mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨hr,hs⟩⟩
  by_cases ne : (univ : Finset ι).Nonempty
  · obtain ⟨s,_,h⟩ := exists_max_image univ (fun s ↦ ((p s).bad H M).card) ne
    have hc := (card_le_card cover).trans (Long.union_bound univ _ h)
    change dropped.card ≤ N*((p s).bad H M).card at hc
    exact (Nat.mul_le_mul_left C hc).trans (by simpa only [Nat.mul_assoc] using one s)
  · have hc := card_le_card cover; rw [not_nonempty_iff_eq_empty.mp ne,biUnion_empty,card_empty] at hc
    change C*dropped.card ≤ _; simp [Nat.eq_zero_of_le_zero hc]

end
end SC.Decode
