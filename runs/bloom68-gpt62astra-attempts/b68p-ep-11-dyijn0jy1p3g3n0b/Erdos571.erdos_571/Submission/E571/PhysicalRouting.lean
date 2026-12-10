import Submission.E571.PhysicalPower

/-! # Routing the branches of a physical kernel

The reserved set includes **all** named vertices, not just the ends of the
link being filled. `Branch` indexes the centers and short leaves of one row;
`PetalBranch t` indexes one shared root per node and one private center per
(cell,petal). A fixed single-row placement gives fresh *interiors*. For
`FullAmple` the private cell centers must also be fresh: the single-row
interface allows the placement to depend on the ban, and the multiple-row
interface chooses among strictly more rows than the ban size.
-/

noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper
/-- The avoidance form of a link is independent of which end is named first. -/
theorem Link.symm {V : Type*} {G : SimpleGraph V} {k A : ℕ} {u v : V}
    (h : Link G k A u v) : Link G k A v u := by
  intro s hs
  obtain ⟨f,h₀,h₁,ha⟩ := h s hs
  refine ⟨f.comp (PathTools.revIso k).toCopy, ?_, ?_, ?_⟩
  · change f (0 : Fin (k+1)).rev = v; rwa [Fin.rev_zero]
  · change f (Fin.last k).rev = u; rwa [Fin.rev_last]
  · intro i hi₀ hi₁
    apply ha i.rev
    · intro eq; exact hi₁ (by simpa using congrArg Fin.rev eq)
    · intro eq; exact hi₀ (by simpa using congrArg Fin.rev eq)

namespace PhysicalPacking

/-- Simultaneously route finitely many links. All their internal positions are
globally injective and miss `reserved`; their ends may have named coincidences. -/
theorem route_links {I V : Type*} [Fintype I] {G : SimpleGraph V} {k A : ℕ}
    (a b : I → V) (reserved : Finset V) (budget : reserved.card + (Nat.card I - 1)*(k-1) ≤ A)
    (links : ∀ i, Link G k A (a i) (b i)) : ∃ f : I → (Path k).Copy G,
    (∀ i, f i 0 = a i ∧ f i (Fin.last k) = b i) ∧
    (∀ i (j : PathTools.Cut k), f i j.val ∉ reserved) ∧
    Injective (fun p : I × PathTools.Cut k => f p.1 p.2.val) := by
  classical
  let ok (i : I) (c : (Path k).Copy G) := c 0 = a i ∧ c (Fin.last k) = b i
  have hsize (c : (Path k).Copy G) : (pathInterior c).card ≤ k-1 :=
    card_image_le.trans (by rw [card_univ, ← Nat.card_eq_fintype_card, Kernel.card_cut])
  obtain ⟨f,hf,hd⟩ := select_fresh ok pathInterior reserved hsize
    (by simpa only [Nat.card_eq_fintype_card] using budget) (by
      intro i s hs
      obtain ⟨c,ha,hb,hc⟩ := links i s hs
      refine ⟨c,⟨ha,hb⟩,disjoint_left.mpr ?_⟩
      intro y hy; obtain ⟨j,rfl⟩ := mem_pathInterior.mp hy
      exact hc _ j.prop.1 j.prop.2)
  refine ⟨f, fun i => (hf i).1, fun i j => disjoint_left.mp (hf i).2 (mem_pathInterior.mpr ⟨j,rfl⟩), ?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  obtain rfl : i = j := by
    by_contra hn
    exact disjoint_iff_ne.mp (hd hn) _ (mem_pathInterior.mpr ⟨u,rfl⟩) _ (mem_pathInterior.mpr ⟨v,rfl⟩) he
  exact Prod.ext rfl (Subtype.ext ((f i).injective he))

end PhysicalPacking
namespace Kernel
variable (K : Kernel) {k A N t : ℕ} {V : Type*} {G : SimpleGraph V}

abbrev Cell := {x // K.IsCell x}
/-- One slot for **every** center, one more for each cell's short leaf. -/
abbrev Branch := K.A ⊕ K.Cell

def branchPos (k : ℕ) : K.Branch → K.Role k := Sum.elim (K.center k) (K.short k)

def branchAnchor (x : K.A) : K.Branch := if h : K.IsCell x then .inr ⟨x,h⟩ else .inl x

@[simp] theorem branchPos_inl (k : ℕ) (x : K.A) : K.branchPos k (.inl x) = K.center k x := rfl
@[simp] theorem branchPos_inr (k : ℕ) (c : K.Cell) : K.branchPos k (.inr c) = K.short k c := rfl
@[simp] theorem branchPos_anchor (k : ℕ) (x : K.A) : K.branchPos k (K.branchAnchor x) = K.anchor k x := by
  by_cases hx : K.IsCell x <;> simp [branchAnchor, anchor, hx]

/-- The only edges to be checked on the named vertices. -/
def Spokes (G : SimpleGraph V) (b : K.Branch → V) : Prop :=
  ∀ c : K.Cell, G.Adj (b (.inl c.val)) (b (.inr c))

/-- A `k`-link per actual unordered kernel bond, in its stored orientation. -/
def BondLinks (k A : ℕ) (G : SimpleGraph V) (b : K.Branch → V) : Prop :=
  ∀ e : K.D.edgeSet, Link G k A (b (.inl e.val.out.1)) (b (.inl e.val.out.2))

theorem bondLinks_iff (k A : ℕ) (G : SimpleGraph V) (b : K.Branch → V) :
    K.BondLinks k A G b ↔ ∀ ⦃x y : K.A⦄, K.D.Adj x y → Link G k A (b (.inl x)) (b (.inl y)) := by
  constructor
  · intro h x y hxy
    obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases hxy
    · exact h e
    · exact (h e).symm
  · exact fun h e => h (K.bond_out_adj e)

private def fillMap (b : K.Branch → V) (f : K.D.edgeSet → (Path k).Copy G) : K.Role k → V :=
  Sum.elim b (fun p : K.D.edgeSet × PathTools.Cut k => f p.1 p.2.val) ∘ (Equiv.sumAssoc ..).symm

private theorem fillMap_atBond (b : K.Branch → V) (f : K.D.edgeSet → (Path k).Copy G)
    (ends : ∀ e : K.D.edgeSet, f e 0 = b (.inl e.val.out.1) ∧ f e (Fin.last k) = b (.inl e.val.out.2))
    (e : K.D.edgeSet) (i : Fin (k+1)) : K.fillMap b f (K.atBond k e i) = f e i := by
  unfold atBond; split
  next h => subst i; exact (ends e).1.symm
  next => split
          next h => subst i; exact (ends e).2.symm
          next => rfl

/-- Given the actual routed paths, splice them into a `Copy` on the original
role type. Useful also when a branch argument builds the paths without `Link`. -/
def copyOfBranchPaths (b : K.Branch ↪ V) (shortAdj : K.Spokes G b) (f : K.D.edgeSet → (Path k).Copy G)
    (ends : ∀ e : K.D.edgeSet, f e 0 = b (.inl e.val.out.1) ∧ f e (Fin.last k) = b (.inl e.val.out.2))
    (inj : Injective (fun p : K.D.edgeSet × PathTools.Cut k => f p.1 p.2.val))
    (away : ∀ e (j : PathTools.Cut k) x, f e j.val ≠ b x) : (K.phys k).Copy G where
  toHom := { toFun := K.fillMap b f
             map_rel' := by
               intro u v huv
               rcases (K.phys_adj_iff k _ _).mp huv with ⟨c,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨e,i,j,h,rfl,rfl⟩
               · exact shortAdj c
               · exact (shortAdj c).symm
               · rw [K.fillMap_atBond b f ends,K.fillMap_atBond b f ends]; exact (f e).toHom.map_adj h }
  injective' := (Sum.elim_injective.mpr ⟨b.injective, inj, fun x p => (away _ p.2 x).symm⟩).comp
    (Equiv.sumAssoc ..).symm.injective

@[simp] theorem copyOfBranchPaths_branch (b : K.Branch ↪ V) (s) (f : K.D.edgeSet → (Path k).Copy G)
    (h₁ h₂ h₃) (x : K.Branch) : K.copyOfBranchPaths b s f h₁ h₂ h₃ (K.branchPos k x) = b x := by cases x <;> rfl
@[simp] theorem copyOfBranchPaths_middle (b : K.Branch ↪ V) (s) (f : K.D.edgeSet → (Path k).Copy G)
    (h₁ h₂ h₃) (e : K.D.edgeSet) (j : PathTools.Cut k) : K.copyOfBranchPaths b s f h₁ h₂ h₃ (K.middle k e j) = f e j.val := rfl
@[simp] theorem copyOfBranchPaths_atBond (b : K.Branch ↪ V) (s) (f : K.D.edgeSet → (Path k).Copy G)
    (h₁ h₂ h₃) (e : K.D.edgeSet) (i : Fin (k+1)) : K.copyOfBranchPaths b s f h₁ h₂ h₃ (K.atBond k e i) = f e i :=
  K.fillMap_atBond b f h₁ e i

/-- Ban size + all shared roots and private centers + interiors of earlier
bond paths. No host parameters occur. -/
def routeBudget (k t m : ℕ) : ℕ := m + (K.bonds+1 + t*K.cellCount) + (t*K.bonds-1)*(k-1)

theorem routeBudget_mono (k t : ℕ) {m n : ℕ} (h : m ≤ n) : K.routeBudget k t m ≤ K.routeBudget k t n :=
  Nat.add_le_add_right (Nat.add_le_add_right h _) _

/-- Fill a prescribed single placement. Only the *interiors* promise to miss
`ban`; already-placed vertices stay fixed, whether or not they are in `ban`. -/
theorem copy_of_branch_links (b : K.Branch ↪ V) (ban : Finset V) (shortAdj : K.Spokes G b)
    (links : K.BondLinks k A G b) (budget : K.routeBudget k 1 ban.card ≤ A) :
    ∃ f : (K.phys k).Copy G, (∀ x, f (K.branchPos k x) = b x) ∧
      ∀ e (j : PathTools.Cut k), f (K.middle k e j) ∉ ban := by
  classical
  let used := ban ∪ univ.image b
  have mem (x : K.Branch) : b x ∈ used := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  have count : used.card ≤ ban.card + (K.bonds+1+K.cellCount) :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans
      (by rw [card_univ, Fintype.card_sum, K.card_nodes, ← K.cellCount_eq_card])) _)
  obtain ⟨f,he,ha,hi⟩ := PhysicalPacking.route_links (fun e : K.D.edgeSet => b (.inl e.val.out.1))
    (fun e => b (.inl e.val.out.2)) used
    ((Nat.add_le_add_right count _).trans (by simpa only [routeBudget, Nat.one_mul, bonds] using budget)) links
  let C := K.copyOfBranchPaths b shortAdj f he hi (fun e j x eq => ha e j (eq ▸ mem x))
  exact ⟨C, fun x => K.copyOfBranchPaths_branch b shortAdj f he hi _ x, fun e j h => ha e j (mem_union_left _ h)⟩

/-- The single-row ampleness transfer. Freshness for already placed private
centers is a necessary separate hypothesis; no freshness of roots is needed. -/
theorem fullAmple_of_branch_links (v : K.A → V) (budget : K.routeBudget k 1 N ≤ A)
    (place : ∀ ban : Finset V, ban.card ≤ N → ∃ b : K.Branch ↪ V,
      (∀ x, b (K.branchAnchor x) = v x) ∧ (∀ c : K.Cell, b (.inl c.val) ∉ ban) ∧
      K.Spokes G b ∧ K.BondLinks k A G b) : K.FullAmple k G N v := by
  intro ban hn
  obtain ⟨b,hv,hc,hs,hl⟩ := place ban hn
  obtain ⟨f,hf,ha⟩ := K.copy_of_branch_links b ban hs hl ((K.routeBudget_mono k 1 hn).trans budget)
  refine ⟨f,fun x => (congrArg f (K.branchPos_anchor k x)).symm.trans ((hf _).trans (hv x)), ?_⟩
  intro r h; obtain ⟨c | ⟨e,j⟩,rfl⟩ := K.exists_private_of_notMem_range_anchor h
  · simpa only [show f (K.privatePos k (.inl c)) = b (.inl c.val) from hf (.inl c.val)] using hc c
  · exact ha e j

/-- In a `t`-petal pattern there is one root per node, and one center per
cell *per petal*. Terminal centers are the shared terminal roots. -/
abbrev PetalBranch (t : ℕ) := K.A ⊕ Fin t × K.Cell

def branchInPetal (i : Fin t) : K.Branch ↪ K.PetalBranch t where
  toFun
    | .inl x => if h : K.IsCell x then .inr (i,⟨x,h⟩) else .inl x
    | .inr c => .inl c.val
  inj' := by
    let fold : K.PetalBranch t → K.Branch := Sum.elim K.branchAnchor (fun p => Sum.inl p.2.val)
    apply LeftInverse.injective (g := fold)
    rintro (x | c)
    · by_cases hx : K.IsCell x <;> simp [hx,fold,branchAnchor]
    · simp [fold,branchAnchor,c.prop]

@[simp] theorem branchInPetal_cell (i : Fin t) (c : K.Cell) :
    K.branchInPetal i (.inl c.val) = .inr (i,c) := dif_pos c.prop
@[simp] theorem branchInPetal_terminal (i : Fin t) {x : K.A} (hx : ¬K.IsCell x) :
    K.branchInPetal i (.inl x) = .inl x := dif_neg hx
@[simp] theorem branchInPetal_short (i : Fin t) (c : K.Cell) :
    K.branchInPetal i (.inr c) = .inl c.val := rfl
@[simp] theorem branchInPetal_anchor (i : Fin t) (x : K.A) :
    K.branchInPetal i (K.branchAnchor x) = .inl x := by
  by_cases hx : K.IsCell x <;> simp [branchAnchor,hx]

/-- Simultaneously complete a prescribed injective placement of the named
vertices of *all* petals. Even the interiors in different petals are distinct. -/
theorem copies_of_petal_branch_links (b : K.PetalBranch t ↪ V) (ban : Finset V)
    (shortAdj : ∀ i, K.Spokes G (b ∘ K.branchInPetal i))
    (links : ∀ i, K.BondLinks k A G (b ∘ K.branchInPetal i))
    (budget : K.routeBudget k t ban.card ≤ A) : ∃ f : Fin t → (K.phys k).Copy G,
      (∀ i x, f i (K.branchPos k x) = b (K.branchInPetal i x)) ∧
      (∀ i e (j : PathTools.Cut k), f i (K.middle k e j) ∉ ban) ∧
      ∀ i j, i ≠ j → ∀ p q, f i (K.privatePos k p) ≠ f j (K.privatePos k q) := by
  classical
  let used := ban ∪ univ.image b
  have mem (x : K.PetalBranch t) : b x ∈ used := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  have count : used.card ≤ ban.card + (K.bonds+1+t*K.cellCount) :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans
      (by rw [card_univ, Fintype.card_sum, K.card_nodes, Fintype.card_prod, Fintype.card_fin, ← K.cellCount_eq_card])) _)
  let B (i : Fin t) := (K.branchInPetal i).trans b
  obtain ⟨f,he,ha,hi⟩ := PhysicalPacking.route_links
    (fun p : Fin t × K.D.edgeSet => B p.1 (.inl p.2.val.out.1)) (fun p => B p.1 (.inl p.2.val.out.2)) used
    ((Nat.add_le_add_right count _).trans (by simpa only [routeBudget, Nat.card_prod, Nat.card_fin, bonds] using budget))
    (fun p => links p.1 p.2)
  let C (i : Fin t) := K.copyOfBranchPaths (B i) (shortAdj i) (fun e => f (i,e)) (fun e => he (i,e))
    (fun p q eq => congrArg (fun z : (Fin t × K.D.edgeSet) × PathTools.Cut k => (z.1.2,z.2))
      (hi (a₁ := ((i,p.1),p.2)) (a₂ := ((i,q.1),q.2)) eq))
    (fun e j x eq => ha (i,e) j (eq ▸ mem (K.branchInPetal i x)))
  have hcell (i : Fin t) (c : K.Cell) : C i (K.privatePos k (.inl c)) = b (.inr (i,c)) :=
    congrArg b (K.branchInPetal_cell i c)
  refine ⟨C,fun i x => K.copyOfBranchPaths_branch (B i) (shortAdj i) _ _ _ _ x,fun i e j hh => ha (i,e) j (mem_union_left _ hh), ?_⟩
  rintro i j hn (c | ⟨e,u⟩) (d | ⟨e',u'⟩) eq
  · rw [hcell,hcell] at eq; exact hn (Prod.mk.inj (Sum.inr.inj (b.injective eq))).1
  · rw [hcell] at eq; exact ha (j,e') u' (eq ▸ mem (.inr (i,c)))
  · rw [hcell] at eq; exact ha (i,e) u (eq ▸ mem (.inr (j,d)))
  · exact hn (congrArg (fun z : (Fin t × K.D.edgeSet) × PathTools.Cut k => z.1.1)
      (hi (a₁ := ((i,e),u)) (a₂ := ((j,e'),u')) eq))

theorem finPower_isContained_of_branch_links (hk : 2 ≤ k) (b : K.PetalBranch t ↪ V)
    (shortAdj : ∀ i, K.Spokes G (b ∘ K.branchInPetal i))
    (links : ∀ i, K.BondLinks k A G (b ∘ K.branchInPetal i))
    (budget : K.routeBudget k t 0 ≤ A) : ((K.rootedPhys hk).finPower t).IsContained G := by
  obtain ⟨f,hr,_,hd⟩ := K.copies_of_petal_branch_links b ∅ shortAdj links budget
  apply K.finPower_isContained_of_copies hk (v := fun x => b (.inl x)) (fun _ _ e => Sum.inl.inj (b.injective e)) f _ hd
  intro i x; simpa only [branchPos_anchor,branchInPetal_anchor] using hr i (K.branchAnchor x)

/-- More disjoint labelled rows than the size of a ban pass its avoidance test. -/
theorem fullAmple_of_copies {v : K.A → V} (hN : N < t) (f : Fin t → (K.phys k).Copy G)
    (roots : ∀ i x, f i (K.anchor k x) = v x)
    (apart : ∀ i j, i ≠ j → ∀ p q, f i (K.privatePos k p) ≠ f j (K.privatePos k q)) : K.FullAmple k G N v := by
  classical
  intro ban hn
  have clean : ∃ i, ∀ p, f i (K.privatePos k p) ∉ ban := by
    by_contra! hits
    choose p hp using hits
    let w (i : Fin t) : ban := ⟨_,hp i⟩
    have hw : Injective w := fun i j eq => by
      by_contra ne; exact apart i j ne (p i) (p j) (congrArg Subtype.val eq)
    have ht := Fintype.card_le_of_injective w hw
    simp only [Fintype.card_fin,Fintype.card_coe] at ht; omega
  obtain ⟨i,hi⟩ := clean
  refine ⟨f i,roots i,fun x hx => ?_⟩
  obtain ⟨p,rfl⟩ := K.exists_private_of_notMem_range_anchor hx; exact hi p

theorem fullAmple_of_petal_branch_links (hN : N < t) (b : K.PetalBranch t ↪ V)
    (shortAdj : ∀ i, K.Spokes G (b ∘ K.branchInPetal i))
    (links : ∀ i, K.BondLinks k A G (b ∘ K.branchInPetal i)) (budget : K.routeBudget k t 0 ≤ A) :
    K.FullAmple k G N (fun x => b (.inl x)) := by
  obtain ⟨f,hr,_,hd⟩ := K.copies_of_petal_branch_links b ∅ shortAdj links budget
  apply K.fullAmple_of_copies hN f _ hd
  intro i x; simpa only [branchPos_anchor,branchInPetal_anchor] using hr i (K.branchAnchor x)

end Kernel
end Erdos571.Upper
