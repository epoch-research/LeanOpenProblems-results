import Submission.EG.LocalRanking

/-! # Local routing at one dyadic cut

The paired left-to-right edges link right-to-left units. Mark forced bridges
and one representative of each half-cell of travel; the remaining links have
an increasing bounded rank. Reading their paths gives the nonbridge runs. -/
namespace EG184
open Finset SimpleGraph
universe u

namespace Local
private theorem map_subtype_univ {α : Type*} (S : Finset α) :
    (univ.val : Multiset S).map Subtype.val = S.val := by
  rw [univ_eq_attach]; exact Multiset.attach_map_val _

open Classical in
private theorem read_runs {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V → ℕ} {l a : ℕ}
    {A B : Finset (V×V)} (H : Links G x l A B)
    (hR : ∀ b : B, cell x l b.val.1 = 2*a+1) (hL : ∀ b : B, cell x l b.val.2 = 2*a)
    (σ : Equiv.Perm B) (M : Finset A) (r : B → ℕ) (hs : ∀ e, σ (H.pre e) = H.post e)
    (hr : ∀ b, r b < 2*(2^l)) (hi : ∀ e ∉ M, r (H.pre e) + linkLen x l (H.pre e).val (H.post e).val ≤ r (H.post e)) :
    ∃ F : Multiset (Track V), (∀ t ∈ F, t.Nice x ∧ cell x l t.src = 2*a+1 ∧ cell x l t.dst = 2*a ∧
        ∀ v ∈ t.vs, cell x (l+1) v = a) ∧
      arcsOf F = B.val + (univ.filter (fun e : A => e ∉ M)).val.map Subtype.val := by
  classical
  let K := univ.filter fun e : A => e ∉ M
  let emb : A ↪ B := ⟨H.pre,H.pre_inj⟩
  let S := K.map emb
  have hinc (b : B) (hb : b ∈ S) : r b < r (σ b) := by
    obtain ⟨e,he,rfl⟩ := mem_map.mp hb
    change r (H.pre e) < r (σ (H.pre e)); rw [hs]
    have h := hi e (mem_filter.mp he).2
    have := H.posR e
    unfold linkLen at h; omega
  obtain ⟨T,hT,hA⟩ := split_perm σ r S hinc
  let R (b : B) := b.val.1
  let L (b : B) := b.val.2
  refine ⟨T.map (expand R L),?_,?_⟩
  · intro t ht
    obtain ⟨t,htT,rfl⟩ := Multiset.mem_map.mp ht
    refine ⟨nice_expand x l a R L hR hL r hr t ?_, hR t.src,by rw [dst_expand]; exact hL _,?_⟩
    · intro z hz
      have h : z ∈ arcsOf T := Multiset.mem_bind.mpr ⟨t,htT,hz⟩
      rw [hA] at h
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨e,he,rfl⟩ := mem_map.mp hb
      change 0 < circ x l (R (H.pre e)) (R (σ (H.pre e))) ∧ _
      change 0 < circ x l (H.pre e).val.1 (σ (H.pre e)).val.1 ∧
        0 < circ x l (H.pre e).val.2 (σ (H.pre e)).val.2 ∧
        r (H.pre e) + linkLen x l (H.pre e).val (σ (H.pre e)).val ≤ r (σ (H.pre e))
      rw [hs]; exact ⟨H.posR _,H.posL _,hi _ (mem_filter.mp he).2⟩
    · intro v hv
      obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ((vs_expand R L t) ▸ hv)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rw [parent_cell]; rcases hb with rfl | rfl
      · rw [hR]; omega
      · rw [hL]; omega
  · rw [assets_expand,hT,hA]
    congr 1
    · exact map_subtype_univ B
    · simp only [S,map_val,Multiset.map_map]
      apply Multiset.map_congr rfl
      intro e _
      change ((H.pre e).val.2,(σ (H.pre e)).val.1) = e.val
      rw [hs]; exact Prod.ext (H.src _) (H.dst _)

end Local
open Local

open Classical in
/-- Quantitative version of the local cut certificate. `GoodLoose` is not needed
separately here: `LocalPairs` already covers every nonskipped incidence. -/
theorem exists_local_cut {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℕ)
    (hx : Function.Injective x) (d : V → V → Bool) (hsym : ∀ u v, G.Adj u v → d v u = !(d u v))
    (l a : ℕ) (skip : V → Option V) (pairs : LocalPairs G x l skip d)
    (received : ∀ v, (receive skip v : ℝ) ≤ bill G x l v + 5)
    (rnd : ∀ (I A : Type u) [Fintype I] [Fintype A], RoundProp I A V) :
    ∃ C : CutOutput V, C.Valid x l a ∧ asset C = (cutArcs G x d l a).val ∧
      ∀ v, ((bStart C v + bEnd C v : ℕ) : ℝ) ≤ 38 + 10*bill G x l v := by
  classical
  let W (u : V) := (turns_nonempty G x hx l skip d pairs u).some
  let P := candidates G x d l a
  let D := P.filter (fun e => ¬tight skip e)
  let A := live G x d l a skip
  let B := reverseUnits G x d l a
  let H : Links G x l A B := (links_nonempty G x d hsym l a skip W).some
  obtain ⟨σ,M,r,hs,hr,hi,hm⟩ := rank_links H rnd
  let K := univ.filter fun e : A => e ∉ M
  obtain ⟨runs,hvalid,hassets⟩ := read_runs H (fun b => (mem_arrows.mp b.property).2.2.1)
    (fun b => (mem_arrows.mp b.property).2.2.2) σ M r hs hr hi
  let C : CutOutput V := ⟨D.val + M.val.map Subtype.val, runs⟩
  refine ⟨C,⟨?_,hvalid⟩,?_,?_⟩
  · intro e he
    apply (fun h : e ∈ P => (mem_arrows.mp h).2.2)
    rcases Multiset.mem_add.mp he with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
      exact (mem_filter.mp i.property).1
  · have part : A.val + D.val = P.val := Multiset.filter_add_not (tight skip) _
    have keep : M.val.map Subtype.val + K.val.map Subtype.val = A.val := by
      rw [← Multiset.map_add, ← map_subtype_univ A]
      congr 1
      have h : (univ.filter (fun e : A => e ∈ M)) = M := by ext; simp
      conv_lhs => lhs; rw [← h]
      exact Multiset.filter_add_not (fun e : A => e ∈ M) _
    change (D.val + M.val.map Subtype.val) + arcsOf runs = _
    rw [hassets]
    change (D.val + M.val.map Subtype.val) + (B.val + K.val.map Subtype.val) = _
    calc
      _ = ((M.val.map Subtype.val + K.val.map Subtype.val) + D.val) + B.val := by ac_rfl
      _ = _ := by rw [keep,part]; exact partition_cut G x d l a
  · intro v
    have loose (e : V×V) (he : e ∈ D) : skip e.1 = some e.2 ∨ skip e.2 = some e.1 := by
      have h := (mem_filter.mp he).2
      by_cases h₁ : skip e.1 = some e.2
      · exact Or.inl h₁
      · exact Or.inr (of_not_not (fun h₂ => h ⟨h₁,h₂⟩))
    have hf := forced_leg D Prod.fst Prod.snd (fun _ _ => Prod.ext) skip loose v
    have ht := forced_leg D Prod.snd Prod.fst (fun _ _ h h' => Prod.ext h' h) skip (fun e he => (loose e he).symm) v
    let cost := (M.filter fun e => v ∈ endsOf e.val).card
    have mkLeg (f : V×V → V) (hh : ∀ e, f e ∈ endsOf e) : ((M.val.map Subtype.val).map f).count v ≤ cost := by
      rw [Multiset.map_map,leg_count]; apply card_le_card; intro e he
      obtain ⟨he,he'⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he,he' ▸ hh _⟩
    have hs' := mkLeg Prod.fst (fun e => mem_insert_self ..)
    have ht' := mkLeg Prod.snd (fun e => mem_insert_of_mem (mem_singleton_self _))
    have hnat : bStart C v + bEnd C v ≤ 2*(1 + receive skip v) + 2*cost := by
      simp only [C,bStart,bEnd,Multiset.map_add,Multiset.count_add]; omega
    have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at hreal
    have hM : (cost:ℝ) ≤ _ := hm v
    push_cast
    linarith [received v]

open Classical in
/-- An absolute per-vertex bridge bound, uniform over all cuts and graphs. -/
theorem local_bound : ∃ C0 : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    (x : V → ℕ) (_hx : Function.Injective x) (d : V → V → Bool)
    (_hsym : ∀ u v, G.Adj u v → d v u = !(d u v)) (l a : ℕ) (skip : V → Option V),
    GoodLoose G x l skip → LocalPairs G x l skip d →
    (∀ v, (receive skip v : ℝ) ≤ bill G x l v + 5) →
    (∀ (I A : Type u) [Fintype I] [Fintype A], RoundProp I A V) →
    ∃ C : CutOutput V, C.Valid x l a ∧ asset C = (cutArcs G x d l a).val ∧
      ∀ v, ((bStart C v + bEnd C v : ℕ) : ℝ) ≤ C0*(1 + bill G x l v) := by
  classical
  refine ⟨38,?_⟩
  intro V _ G x hx d hsym l a skip _ pairs received rnd
  obtain ⟨C,hvalid,heq,hcost⟩ := exists_local_cut G x hx d hsym l a skip pairs received rnd
  refine ⟨C,hvalid,heq,fun v => (hcost v).trans ?_⟩
  have hn : 0 ≤ bill G x l v := by unfold bill; apply sum_nonneg; intro i _; split <;> positivity
  norm_num; linarith

end EG184
