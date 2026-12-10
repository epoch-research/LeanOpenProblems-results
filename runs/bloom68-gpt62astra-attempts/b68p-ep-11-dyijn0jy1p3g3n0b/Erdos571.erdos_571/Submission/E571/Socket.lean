import Submission.E571.SocketRestart

/-! # Socket restart for the actual subdivided kernel family

* `SocketScaffold.restart`: one backward transfer, between different labelled
  trees and with ampleness always referring to the actual kernel.
* `Kernel.rare_of_forbidden_grow`, `Kernel.prefix_socket_uniform`,
  `Kernel.prefix_socket`: iteration of the transfer.
* `HostSeq.rare_long_link`, `HostSeq.long_socket_input`: base-path conversion
  with no parity restriction on the sampling scaffold.

The threshold at prefix `K` with remaining digits `ts` is `K.suffixBudget k ts N`.
The rectangular count, the fresh-column splice, and the oriented lift of a
physical row are separately available in the imported socket modules. -/
noncomputable section
open SimpleGraph Function Filter
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
namespace Kernel

private theorem base_tip_cases (x : base.A) : x = base.tip0 ∨ x = base.tip1 := by
  change Fin 2 at x; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem base_tips_adj : base.D.Adj base.tip0 base.tip1 := by
  change (⊤ : SimpleGraph (Fin 2)).Adj 0 1; decide

/-- Ordered path isomorphism for the base physical graph, independent of the
chosen `Sym2.out` orientation of its single bond. -/
def basePathIso {k : ℕ} (hk : 0 < k) : Path k ≃g base.phys k := by
  let f := base.fromEndCopy k base_tips_adj
  exact { toEquiv := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
            ⟨f.injective,by rw [Nat.card_fin,base.card_role hk,physicalEdges_base]⟩)
          map_rel_iff' := fun {x y} => TreeCount.adj_iff_of_connected_copy (PathTools.isTree k).connected
            (base.phys_isTree hk).isAcyclic f }

@[simp] theorem basePathIso_zero {k : ℕ} (hk : 0 < k) : basePathIso hk 0 = base.anchor k base.tip0 :=
  (base.fromEnd_zero hk base_tips_adj).trans (base.anchor_of_not_cell k base.not_cell_tip0).symm
@[simp] theorem basePathIso_last {k : ℕ} (hk : 0 < k) : basePathIso hk (Fin.last k) = base.anchor k base.tip1 :=
  (base.fromEnd_last hk base_tips_adj).trans (base.anchor_of_not_cell k base.not_cell_tip1).symm

/-- Exact threshold-preserving identification: no packing-to-avoidance loss is
needed when the actual prefix is the single bond. -/
theorem base_fullAmple_iff_link {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k) (A : ℕ) (v : base.A → V) :
    base.FullAmple k G A v ↔ Link G k A (v base.tip0) (v base.tip1) := by
  let e := basePathIso hk
  have e₀ : e 0 = base.anchor k base.tip0 := basePathIso_zero hk
  have e₁ : e (Fin.last k) = base.anchor k base.tip1 := basePathIso_last hk
  constructor
  · intro h ban hb
    obtain ⟨g,hg,ha⟩ := h ban hb
    refine ⟨g.comp e.toCopy, (congrArg g e₀).trans (hg _), (congrArg g e₁).trans (hg _), ?_⟩
    intro x hx₀ hx₁
    apply ha (e x)
    rintro ⟨y,he⟩
    rcases base_tip_cases y with rfl | rfl
    · exact hx₀ (e.injective (he.symm.trans e₀.symm))
    · exact hx₁ (e.injective (he.symm.trans e₁.symm))
  · intro h ban hb
    obtain ⟨g,h₀,h₁,ha⟩ := h ban hb
    refine ⟨g.comp e.symm.toCopy,?_,?_⟩
    · intro x
      rcases base_tip_cases x with rfl | rfl
      · change g (e.symm _) = _; rwa [← e₀, e.symm_apply_apply]
      · change g (e.symm _) = _; rwa [← e₁, e.symm_apply_apply]
    · intro x hx
      apply ha (e.symm x)
      · intro h; exact hx ⟨base.tip0,e₀.symm.trans ((congrArg e h.symm).trans (e.apply_symm_apply x))⟩
      · intro h; exact hx ⟨base.tip1,e₁.symm.trans ((congrArg e h.symm).trans (e.apply_symm_apply x))⟩

/-- Designate the endpoints in order, not the bond interiors of the actual path. -/
def pathPos (m : ℕ) (x : base.A) : Fin (m+1) := if x = base.tip0 then 0 else Fin.last m

@[simp] theorem pathPos_tip0 (m : ℕ) : pathPos m base.tip0 = 0 := if_pos rfl
@[simp] theorem pathPos_tip1 (m : ℕ) : pathPos m base.tip1 = Fin.last m := if_neg base.tips_ne.symm

/-- At `m ≥ 3` the two penultimate positions are distinct and are not designated.
The theorem intentionally does not claim this for a two-edge scaffold. -/
def pathScaffold {m : ℕ} (hm : 3 ≤ m) : SocketScaffold base (Path m) (pathPos m) := by
  let w : Fin (m+1) := ⟨1,by omega⟩
  let z : Fin (m+1) := ⟨m-1,by omega⟩
  refine ⟨PathTools.isTree m,?_,w,z,?_,?_,?_,?_,?_⟩
  · intro x y h
    rcases base_tip_cases x with rfl | rfl <;> rcases base_tip_cases y with rfl | rfl <;> try rfl
    all_goals simp only [pathPos_tip0,pathPos_tip1,Fin.ext_iff,Fin.val_zero,Fin.val_last] at h; omega
  · intro x; simp only [pathPos_tip0,pathGraph_adj,Fin.val_zero,Fin.ext_iff]; dsimp [w]; omega
  · intro x; simp only [pathPos_tip1,pathGraph_adj,Fin.val_last,Fin.ext_iff]; dsimp [z]; have := x.isLt; omega
  · intro h; have he : 1 = m-1 := congrArg Fin.val h; omega
  · rintro ⟨x,h⟩; rcases base_tip_cases x with rfl | rfl <;>
      simp only [pathPos_tip0,pathPos_tip1,Fin.ext_iff,Fin.val_zero,Fin.val_last] at h <;> dsimp [w] at h <;> omega
  · rintro ⟨x,h⟩; rcases base_tip_cases x with rfl | rfl <;>
      simp only [pathPos_tip0,pathPos_tip1,Fin.ext_iff,Fin.val_zero,Fin.val_last] at h <;> dsimp [z] at h <;> omega

end Kernel
namespace HostSeq
open Kernel
variable {β : ℝ} (H : HostSeq β)

/-- One fixed threshold works on *all* long path scaffolds. The `k` in `Link`
is the actual bond length, not the length `m` of the map being counted. -/
theorem rare_long_link {k : ℕ} (hk : 0 < k) (ds : List Engel.Digit) {N : ℕ}
    (avoid : ∀ᶠ i in atTop, ∀ v, ¬(family ds).FullAmple k (H.G i) N v) (m : ℕ) (hm : 3 ≤ m) :
    H.Rare (Path m) (fun i f => Link (H.G i) k (base.suffixBudget k ds N) (f 0) (f (Fin.last m))) := by
  have hr := rare_of_forbidden_grow H base hk ds N avoid (pathScaffold hm)
  apply H.rare_mono _ _ hr
  intro i f hl
  apply (base_fullAmple_iff_link hk _ _).mpr
  simpa only [comp_apply,pathPos_tip0,pathPos_tip1] using hl

/-- Exactly the long-path premise of `HostSeq.light_le_of_rare_links`. -/
theorem long_socket_input {k : ℕ} (hk : 0 < k) (ds : List Engel.Digit) {N : ℕ}
    (avoid : ∀ i v, ¬(family ds).FullAmple k (H.G i) N v) :
    ∀ m, 3 ≤ m → m ≤ k → ∃ A, H.Rare (Path m) (fun i f => Link (H.G i) k A (f 0) (f (Fin.last m))) :=
  fun m hm _ => ⟨_,H.rare_long_link hk ds (Eventually.of_forall avoid) m hm⟩

end HostSeq
end Erdos571.Upper
