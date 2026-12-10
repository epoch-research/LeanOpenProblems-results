import Submission.SkipPlans
import Submission.SkipAttach
import Submission.SkipCounts

/-!
# The skip-word count for arbitrary trees

On growing a schedule by one leaf, the live configurations are exactly the new configurations.
To bound the lost ones, reroot the old schedule with the desired parent at its second endpoint.
Peel all other roles into the *waste* word. The free word and the second endpoint stay unchanged,
so this injects the losses into dead configurations of a single edge.
-/

open SimpleGraph

namespace SkipTree

section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [Inhabited W]
variable {p q : Plan V} {G : SimpleGraph W}

/-- Transferring a configuration changes only the proof fields: the two schedules have
identical roles and parent slot multiplicities, and their edges agree up to reversal. -/
private def transfer (h : Plan.Rel p q) (c : Cfg p G) : Cfg q G where
  f := c.f
  slots := c.slots
  free := c.free
  waste := c.waste
  outside v hv := c.outside v (fun hh ↦ hv (h.roles.mem_iff.mp hh))
  map_edge a b hab := (h.edges a b hab).elim (c.map_edge a b) (fun h' ↦ (c.map_edge b a h').symm)
  size_slots v := (c.size_slots v).trans (h.parents.count_eq v)
  skips := c.skips
  bag := by rw [← Multiset.coe_eq_coe.mpr (h.roles.map c.f)]; exact c.bag

private lemma transfer_inj (h : Plan.Rel p q) : Function.Injective (transfer (G := G) h) :=
  fun _ _ e ↦ Cfg.ext (congrArg (fun v : Cfg q G ↦ v.f) e) (congrArg (fun v : Cfg q G ↦ v.slots) e)
    (congrArg (fun v : Cfg q G ↦ v.free) e) (congrArg (fun v : Cfg q G ↦ v.waste) e)

/-- Either word can be used as temporary storage when stripping leaves. -/
private def swapWords (c : Cfg p G) : Cfg p G :=
  { c with free := c.waste, waste := c.free, bag := by rw [add_right_comm]; exact c.bag }

private lemma swapWords_injective : Function.Injective (swapWords (p := p) (G := G)) :=
  fun _ _ e ↦ congrArg swapWords e

/-- Strip the nonroot roles in reverse schedule order using `waste`, not `free`. -/
private lemma compress (hp : p.Legal) (G : SimpleGraph W) :
    ∃ j : Cfg p G ↪ Cfg (Plan.seed p.x p.y) G,
      ∀ c, (j c).free = c.free ∧ (j c).f p.y = c.f p.y := by
  induction hp with
  | seed x y hxy => exact ⟨Function.Embedding.refl _, fun _ ↦ ⟨rfl,rfl⟩⟩
  | @add p hp a z ha hz ih =>
    obtain ⟨j,hj⟩ := ih
    let e := attachEquiv hp a z ha hz G
    let k (c : Cfg (p.add a z) G) := swapWords ((e.symm (swapWords c)).1)
    have hi : Function.Injective k :=
      swapWords_injective.comp (Subtype.val_injective.comp (e.symm.injective.comp swapWords_injective))
    refine ⟨⟨fun c ↦ j (k c), j.injective.comp hi⟩, fun c ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := hj (k c)
    refine ⟨h₁.trans (attach_back_waste hp a z ha hz G (swapWords c)), h₂.trans ?_⟩
    exact attach_back_old_f hp a z ha hz G (swapWords c) (x := p.y) (by simp [Plan.roles])

private lemma finite_cfg (hp : p.Legal) : Finite (Cfg p G) :=
  let ⟨j,_⟩ := compress hp G
  Finite.of_injective j j.injective

/-- The number lost at any chosen role is bounded by the same seed loss. -/
private lemma dead_bound (hp : p.Legal) (a : V) (ha : a ∈ p.roles) (G : SimpleGraph W) :
    Nat.card {c : Cfg p G // ¬Live a c} ≤ Fintype.card W * C W := by
  obtain ⟨q,hq,hya,hrel⟩ := Plan.reroot hp ha
  obtain ⟨j,hj⟩ := compress hq G
  let map : {c : Cfg p G // ¬Live a c} → {d : Cfg (Plan.seed q.x q.y) G // ¬Live q.y d} :=
    fun c ↦ ⟨j (transfer hrel c.1), by
      rintro ⟨w,hw,hw'⟩
      obtain ⟨hF,hy⟩ := hj (transfer hrel c.1)
      apply c.2
      rw [hF] at hw
      rw [hy,hya] at hw'
      exact ⟨w,hw,hw'⟩⟩
  have hi : Function.Injective map := fun c d e ↦
    Subtype.ext ((transfer_inj hrel) (j.injective (congrArg Subtype.val e)))
  exact (Nat.card_le_card_of_injective _ hi).trans (card_seed_dead_le G q.x q.y)

/-- Starting at the seed we lose at most `|W| * C W` configurations per additional edge. -/
private theorem mass_bound (hp : p.Legal) (G : SimpleGraph W) :
    2 * G.edgeSet.ncard * C W ≤ Nat.card (Cfg p G) + p.steps.length * (Fintype.card W * C W) := by
  classical
  induction hp with
  | seed x y hxy => simpa [Plan.seed] using card_seed_lower G hxy
  | @add p hp a z ha hz ih =>
    have := finite_cfg (G := G) hp
    have hsplit := Nat.card_congr (Equiv.sumCompl (fun c : Cfg p G ↦ Live a c))
    rw [Nat.card_sum, Nat.card_congr (attachEquiv hp a z ha hz G)] at hsplit
    have hd := dead_bound hp a ha G
    change 2 * G.edgeSet.ncard * C W ≤ Nat.card (Cfg (p.add a z) G) +
      (p.steps ++ [(a,z)]).length * (Fintype.card W * C W)
    simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    omega

private lemma inj_of_cfg (hp : p.Legal) (hall : ∀ v, v ∈ p.roles) (c : Cfg p G) : Function.Injective c.f := by
  have he : (↑(p.roles.map c.f) : Multiset W) ≤ Finset.univ.val := by
    rw [←c.bag]
    apply le_trans _ (le_add_of_nonneg_right zero_le)
    apply le_trans _ (le_add_of_nonneg_right zero_le)
    exact le_add_of_nonneg_right zero_le
  have hn := Multiset.coe_nodup.mp (Multiset.nodup_of_le he Finset.univ.nodup)
  intro a b h
  exact (List.nodup_map_iff_inj_on hp.nodup).mp hn _ (hall a) _ (hall b) h

/-- Strictly more than `(t−2)n/2` edges suffice for a tree of order `t ≥ 2`. -/
theorem contained_of_dense_tree [Nontrivial V] (T : SimpleGraph V) (hT : T.IsTree) (G : SimpleGraph W)
    (hd : (Fintype.card V - 2) * Fintype.card W < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  obtain ⟨p,hp,hall,hed⟩ := Plan.exists_of_tree T hT
  have huniv : p.roles.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hall)
  have hlen := List.toFinset_card_of_nodup hp.nodup
  rw [huniv, Finset.card_univ] at hlen
  simp only [Plan.roles, List.length_cons, List.length_map] at hlen
  have hs : Fintype.card V - 2 = p.steps.length := by omega
  rw [hs] at hd
  have hlt := Nat.mul_lt_mul_of_pos_right hd (C_pos W)
  rw [Nat.mul_assoc p.steps.length] at hlt
  have hle := mass_bound hp G
  have hc : 0 < Nat.card (Cfg p G) := by omega
  obtain ⟨c⟩ := (Nat.card_pos_iff.mp hc).1
  exact ⟨⟨⟨c.f,fun {a b} h ↦ (hed a b h).elim (c.map_edge a b) (fun he ↦ (c.map_edge b a he).symm)⟩,
    inj_of_cfg hp hall c⟩⟩

end
end SkipTree
