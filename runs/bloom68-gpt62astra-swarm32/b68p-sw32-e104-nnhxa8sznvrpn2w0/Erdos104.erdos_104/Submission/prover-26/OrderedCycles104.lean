import Submission.UnitLocalize104
import Submission.JoinCycle104

/-! # Ordered cyclic rank diagrams of arbitrary dense unit-circle configurations -/
namespace Erdos104.Localize
open Finset RankBlocks
open scoped EuclideanGeometry

/-- On an individual ordered profile, any finite set of actual sites can be
listed without repetitions in order of their abscissas, with the same variation budget. -/
theorem OrderedData.branchList {α : Type*} {P S : Finset α} {tri : α → Finset α}
    (A : OrderedData P S tri) (p : α) (j : Bool) (T : Finset α)
    (hT : ∀ c ∈ T, A.f p j (A.pos c).1 = (A.pos c).2) :
    ∃ l : List α, l.Nodup ∧ (∀ c, c ∈ l ↔ c ∈ T) ∧
      variation rdist (l.map (A.ranker ∘ A.pos)) ≤ 4*P.card := by
  classical
  rcases T.eq_empty_or_nonempty with rfl|hn
  · exact ⟨[],by simp,by simp,by simp [variation]⟩
  let x := fun c => (A.pos c).1
  let X := T.image x
  have xinj : Set.InjOn x T := by
    intro a ha b hb hab
    apply A.pos_inj
    exact Prod.ext hab (by rw [← hT a ha, ← hT b hb, show (A.pos a).1 = _ from hab])
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr (hn.image x)).ne'
  let e := X.orderIsoOfFin hm
  have hrep (z : X) : ∃ c ∈ T, x c = (z : ℝ) := (mem_image.mp z.2)
  choose rep hrepT hrepX using hrep
  let idx (k : ℕ) : Fin (m+1) := ⟨min k m, by omega⟩
  let w (k : ℕ) : α := rep (e (idx k))
  let t (k : ℕ) : ℝ := (e (idx k)).val
  have hw (k : ℕ) : w k ∈ T := hrepT _
  have hx (k : ℕ) : x (w k) = t k := hrepX _
  have hp (k : ℕ) : A.pos (w k) = (t k, A.f p j (t k)) :=
    Prod.ext (hx k) ((hT _ (hw _)).symm.trans (congrArg (A.f p j) (hx k)))
  have ht : Monotone t := fun a b hab => e.monotone (min_le_min_right m hab : (idx a).val ≤ _)
  let l := (List.range (m+1)).map w
  refine ⟨l,?_,?_,?_⟩
  · apply List.nodup_range.map_on
    intro a ha b hb h
    have h1 : idx a = idx b := e.injective (Subtype.ext ((hx a).symm.trans ((congrArg x h).trans (hx b))))
    have h2 := congrArg Fin.val h1
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simpa [idx,min_eq_left (Nat.lt_succ_iff.mp ha'), min_eq_left (Nat.lt_succ_iff.mp hb')] using h2
  · intro c
    constructor
    · rintro hc
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      exact hw k
    · intro hc
      let z : X := ⟨x c,mem_image_of_mem x hc⟩
      let k := e.symm z
      have he : idx k.val = k := Fin.ext (min_eq_left (Nat.lt_succ_iff.mp k.isLt))
      refine List.mem_map.mpr ⟨k, List.mem_range.mpr k.isLt, xinj (hw _) hc ?_⟩
      rw [hx]; simp [t,he,k,z]
  · change variation rdist (((List.range (m+1)).map w).map (A.ranker ∘ A.pos)) ≤ _
    rw [List.map_map, variation_map_range]
    simpa only [Function.comp_apply,hp] using A.var p j t ht m

/-- All marked sites on each true primary are visited by one cyclic permutation.
Closing each arc and joining its two branches are charged by the diameter of the rank box. -/
theorem OrderedData.cycles {α : Type*} [DecidableEq α] {P S : Finset α} {tri : α → Finset α}
    (A : OrderedData P S tri) :
    ∃ σ : α → Equiv.Perm α,
      (∀ p, (σ p).IsCycleOn {c | c ∈ S ∧ p ∈ tri c}) ∧
      (∀ p, ∑ c ∈ S.filter (fun c => p ∈ tri c),
        rdist ((A.ranker ∘ A.pos) c) ((A.ranker ∘ A.pos) ((σ p) c)) ≤ 12*P.card) := by
  classical
  let r := A.ranker ∘ A.pos
  have make (p : α) : ∃ s : Equiv.Perm α, s.IsCycleOn {c | c ∈ S ∧ p ∈ tri c} ∧
      (∑ c ∈ S.filter (fun c => p ∈ tri c), rdist (r c) (r (s c))) ≤ 12*P.card := by
    let M := S.filter (fun c => p ∈ tri c)
    let up (c : α) := A.f p true (A.pos c).1 = (A.pos c).2
    let T := M.filter up
    let B := M.filter fun c => ¬up c
    have hB : ∀ c ∈ B, A.f p false (A.pos c).1 = (A.pos c).2 := by
      intro c hc
      have hm := mem_filter.mp (mem_filter.mp hc).1
      obtain ⟨j,hj⟩ := A.occ c hm.1 p hm.2
      cases j with
      | false => exact hj
      | true => exact False.elim ((mem_filter.mp hc).2 hj)
    obtain ⟨l₀,h₀,hm₀,hv₀⟩ := A.branchList p false B hB
    obtain ⟨l₁,h₁,hm₁,hv₁⟩ := A.branchList p true T fun c hc => (mem_filter.mp hc).2
    have hd : l₀.Disjoint l₁ := by
      intro c hc hc'
      exact (mem_filter.mp ((hm₀ c).mp hc)).2 ((mem_filter.mp ((hm₁ c).mp hc')).2)
    have hM (c : α) : c ∈ l₀ ++ l₁ ↔ c ∈ S ∧ p ∈ tri c := by
      simp only [List.mem_append, hm₀,hm₁,B,T,M,mem_filter]
      tauto
    obtain ⟨s,hs,hle⟩ := JoinCycle.ordered_cycle α r l₀ l₁ P.card
      (List.nodup_append.mpr ⟨h₀,h₁,fun a ha b hb he => hd ha (he.symm ▸ hb)⟩) (fun c hc => A.bound c ((hM c).mp hc).1) hv₀ hv₁
    refine ⟨s,?_,?_⟩
    · simpa only [hM] using hs
    · have heq : (l₀ ++ l₁).toFinset = S.filter (fun c => p ∈ tri c) := by ext c; simpa only [List.mem_toFinset,mem_filter] using hM c
      simpa only [heq] using hle
  choose σ hs hv using make
  exact ⟨σ,hs,hv⟩

/-- A positive-density family of actual unit circles yields a bounded-jump successor
diagram on the integer rank square. `tri` is held fixed: all its constraints, including
any prior forbidden-distance tests, survive restriction to the subfamily `S`. -/
theorem exists_unit_cycles (P C : Finset ℝ²) (tri : ℝ² → Finset ℝ²)
    (htri : ∀ c ∈ C, tri c ⊆ P ∧ (tri c).card = 3 ∧ ∀ p ∈ tri c, dist p c = 1)
    (d : ℕ) (hd : 0 < d) (hlarge : 128*d ≤ P.card) (hden : P.card^2 ≤ d*C.card) :
    ∃ S ⊆ C, P.card^2 ≤ 2048*(8*d)^3*S.card ∧
      ∃ (r : ℝ² → Rank) (σ : ℝ² → Equiv.Perm ℝ²), Set.InjOn r S ∧
        (∀ c ∈ S, (r c).1 < P.card ∧ (r c).2 < P.card) ∧
        (∀ p, (σ p).IsCycleOn {c | c ∈ S ∧ p ∈ tri c}) ∧
        (∀ p, ∑ c ∈ S.filter (fun c => p ∈ tri c), rdist (r c) (r (σ p c)) ≤ 12*P.card) := by
  classical
  have hp : ∀ x y, x ≠ y → (C.filter (fun c => x ∈ tri c ∧ y ∈ tri c)).card ≤ 2 := by
    intro x y hxy
    refine (card_le_card ?_).trans (card_unit_centers_through_pair_le_two C hxy)
    intro c hc
    obtain ⟨hcC, hx, hy⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hcC, (htri c hcC).2.2 x hx, (htri c hcC).2.2 y hy⟩
  obtain ⟨S,hSC,hS,⟨A⟩⟩ := ordered_data_of_profiles circleProfiles P C tri htri hp d hd hlarge hden
  obtain ⟨σ,hs,hv⟩ := A.cycles
  exact ⟨S,hSC,hS,A.ranker ∘ A.pos,σ,A.inj,A.bound,hs,hv⟩

end Erdos104.Localize
