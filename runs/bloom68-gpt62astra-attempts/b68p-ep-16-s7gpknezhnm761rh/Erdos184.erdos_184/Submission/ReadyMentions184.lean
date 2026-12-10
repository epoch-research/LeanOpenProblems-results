import Submission.ReadyCut184
import Submission.ReadySupply184

/-! Project each surviving excursion from its left cell through its chosen
right node to its right cell. A stationary hop makes no mention. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

structure Labels (T : Family F) where
  mentions : Ribbon V → Finset (Key V)
  known : ∀ p ∈ T.rs, mentions p ⊆ J.keys B.H
  localOnly : ∀ p ∈ T.rs, p.flag = none → mentions p = ∅
  conn : ∀ p ∈ T.rs, (keyGraph (mentions p)).Reachable (.inl (J.cell p.start)) (.inl (J.cell p.stop))
  load : ∀ k ∈ J.keys B.H, (2*10^8 : ℝ)*((T.rs.filter (fun p => k ∈ mentions p)).length : ℝ) ≤ J.W B.Z B.H k

private theorem walk_run (H : Finset V) (via : Tri V → V) (K : Finset (Key V)) (p : Ribbon V)
    (cover : ∀ a ∈ p.trips, hopKeys J H a (via a) ⊆ K) :
    (keyGraph K).Reachable (.inl (J.cell p.start)) (.inl (J.cell p.stop)) := by
  obtain ⟨f,x,r⟩ := p
  induction r generalizing x with
  | nil => exact .refl _
  | cons v r ih =>
    obtain ⟨l,z⟩ := v
    let y := via (x,l,z)
    let n := J.node H y
    have arm (c : Finset V) (hc : c = J.cell x ∨ c = J.cell z) : (keyGraph K).Reachable (.inl c) n := by
      by_cases h : n = .inl c
      · rw [h]
      · apply SimpleGraph.Adj.reachable
        refine ⟨Ne.symm h,(c,n),cover (x,l,z) List.mem_cons_self (Finset.mem_filter.mpr ⟨?_,h⟩),Or.inl ⟨rfl,rfl⟩⟩
        rcases hc with rfl | rfl <;> simp [n,y]
    rw [stop_cons]
    exact ((arm _ (.inl rfl)).trans (arm _ (.inr rfl)).symm).trans (ih z (fun a ha => cover a (List.mem_cons_of_mem _ ha)))

noncomputable def tripKeys (J : Scene V t) (H : Finset V) (via : Tri V → V) (p : Ribbon V) :=
  (regList p).toFinset.biUnion fun a => hopKeys J H a (via a)

theorem mem_tripKeys {H : Finset V} {via : Tri V → V} {p : Ribbon V} {k : Key V} :
    k ∈ tripKeys J H via p ↔ ∃ a ∈ regList p, k ∈ hopKeys J H a (via a) := by simp [tripKeys]

private theorem mentioned_le (H : Finset V) (via : Tri V → V) (k : Key V) (ps : List (Ribbon V)) :
    (ps.filter (fun p => k ∈ tripKeys J H via p)).length ≤
      ((ps.flatMap regList).filter (fun a => k ∈ hopKeys J H a (via a))).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.filter_append,List.length_append]
    by_cases h : k ∈ tripKeys J H via p
    · obtain ⟨a,ha,hk⟩ := mem_tripKeys.mp h
      have mem : a ∈ (regList p).filter (fun a => k ∈ hopKeys J H a (via a)) := List.mem_filter.mpr ⟨ha,by simpa using hk⟩
      have pos := List.length_pos_of_mem mem
      simp [h]; omega
    · simp [h]; omega

/-- Different ribbons mentioning a key have distinct witnessing excursions:
their concatenated regular trip list has no duplicates. -/
theorem labels_of_supply (D T : Family F) (H : Supply D)
    (ha : ∀ p ∈ T.rs, ∀ a ∈ regList p, a ∈ regularTrips D.rs \ H.bad) : Nonempty (Labels T) := by
  classical
  let keys := tripKeys J B.H H.via
  refine ⟨⟨keys,?_,?_,?_,?_⟩⟩
  · intro p hp k hk
    obtain ⟨a,hap,hk⟩ := mem_tripKeys.mp hk
    have hreg := (Finset.mem_sdiff.mp (ha p hp a hap)).1
    have f := Charge.trip_facts D hreg
    have hy := (Finset.mem_filter.mp (H.valid a hreg)).1
    have hn : J.node B.H (H.via a) ∈ J.cl.image Sum.inl ∪ B.H.image Sum.inr := by
      by_cases h : H.via a ∈ B.H <;> simp [Scene.node,h,(J.core_spec hy).1]
    have cell {v : V} (hv : v ∈ active J B.Z P.col) : J.cell v ∈ J.cl :=
      (J.core_spec (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hk).1 with rfl | hk
    · exact Finset.mem_product.mpr ⟨cell f.left,hn⟩
    · obtain rfl := Finset.mem_singleton.mp hk
      exact Finset.mem_product.mpr ⟨cell f.right,hn⟩
  · intro p _ hf; simp [keys,tripKeys,regList,hf]
  · intro p hp; cases h : p.flag with
    | none => rw [((T.good p hp).exc h).2 p.stop (stop_in_anchors p)]
    | some g =>
      apply walk_run B.H H.via
      intro a ha k hk; apply mem_tripKeys.mpr ⟨a,?_,hk⟩; simpa [regList,h] using ha
  · intro k hk; apply le_trans _ (H.demand k hk); apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Nat.cast_le.mpr
    apply le_trans (mentioned_le B.H H.via k T.rs)
    have nd := regLists_nodup T.rs (fun p hp => (T.good p hp).simple) T.disj
    rw [← List.toFinset_card_of_nodup (nd.filter _)]
    apply Finset.card_le_card; intro a ha'
    obtain ⟨h,hk⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha')
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp h
    exact Finset.mem_filter.mpr ⟨ha p hp a hm,of_decide_eq_true hk⟩

end EG184.Readying
