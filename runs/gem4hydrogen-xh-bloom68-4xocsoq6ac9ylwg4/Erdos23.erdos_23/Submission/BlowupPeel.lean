import Submission.EGSFree

/-!
# Blowup Reduction, Minimum-Degree Peeling, and High-Density `[0.39998, 0.50]` Elimination

This file proves:
1. Induced-subset `bipDelOn` and `minBipDelOn` calculus (`edgesOn`, `degOn`, peeling bounds).
2. Balanced blowup `G[M] = G.comap Prod.fst` preserves `CliqueFree 3` and satisfies
   `M^2 * minBipDelOn G univ ≤ minBipDelOn (G.comap Prod.fst) univ`.
3. Stage 1 peeling (`degOn ≤ 0.15999 * |S|`): any counterexample produces a non-empty induced
   subgraph on `S₀` with `|S₀| ≥ 2 * M`, `|S₀|^2 + 25 * M^2 ≤ 25 * minBipDelOn G' S₀`,
   and pointwise `15999 * |S₀| < 100000 * degOn G' S₀ v`.
4. Stage 2 high-density elimination (`stage2_high_density_contradiction`): any triangle-free
   graph on `S₀` (`|S₀| ≥ 2000000`) with `|S₀|^2 < 25 * minBipDelOn G' S₀` and normalized edge
   density `ρ(S₀) ≥ 0.39998` either reaches a late-stop induced subgraph `S_late` with
   `ρ(S_late) ≥ 0.4001` and `t(S_late) ≥ 0.0794` (`|S_late| ≥ 1995000`), or yields an immediate
   contradiction via Häggkvist's `C₅`-homomorphism theorem, rational `C₅` stability SOS, and
   the 5-cut degree bound (`five_cut_deg_bound`).
-/

namespace Erdos23

open SimpleGraph Finset Fintype

section SubsetCut

variable {V : Type*} [Fintype V] [DecidableEq V]

def edgePredOn (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S ∧ v ∈ S), fun _ _ => by simp [and_comm]⟩

def edgesOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => edgePredOn S e = true)

private def edgeMonoPred' (c : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (c u = c v), fun _ _ => by simp [eq_comm]⟩

def bipDelOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (c : V → Bool) : ℕ :=
  (G.edgeFinset.filter (fun e => edgePredOn S e = true ∧ edgeMonoPred' c e = true)).card

noncomputable def minBipDelOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  bipDelOn G S (Classical.choose (Finset.exists_min_image
    (Finset.univ : Finset (V → Bool)) (bipDelOn G S)
    ⟨fun _ => true, Finset.mem_univ _⟩))

def degOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

lemma minBipDelOn_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (c : V → Bool) :
    minBipDelOn G S ≤ bipDelOn G S c := by
  classical
  have hspec := Classical.choose_spec (Finset.exists_min_image
    (Finset.univ : Finset (V → Bool)) (bipDelOn G S)
    ⟨fun _ => true, Finset.mem_univ _⟩)
  exact hspec.2 c (Finset.mem_univ c)

lemma exists_eq_minBipDelOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ c : V → Bool, bipDelOn G S c = minBipDelOn G S :=
  ⟨_, rfl⟩

lemma le_minBipDelOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {k : ℕ}
    (h : ∀ c : V → Bool, k ≤ bipDelOn G S c) : k ≤ minBipDelOn G S :=
  h _

lemma edgesOn_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgesOn G Finset.univ = G.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [edgesOn, edgePredOn]

lemma erdos23_of_minBipDelOn_univ_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : minBipDelOn G Finset.univ ≤ k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (letI := Classical.decRel H.Adj; (G.edgeFinset \ H.edgeFinset).card ≤ k) := by
  classical
  obtain ⟨c, hc⟩ := exists_eq_minBipDelOn G Finset.univ
  let s : Set V := {v | c v = true}
  let H : SimpleGraph V := G.between s sᶜ
  refine ⟨H, G.between_le, SimpleGraph.between_isBipartite disjoint_compl_right, ?_⟩
  have hsub : G.edgeFinset \ H.edgeFinset ⊆
      G.edgeFinset.filter (fun e => edgePredOn Finset.univ e = true ∧ edgeMonoPred' c e = true) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    obtain ⟨heG, heH⟩ := he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
      have heH' : ¬ H.Adj u v := fun hadj =>
        heH (by convert (H.mem_edgeFinset.mpr (by rw [SimpleGraph.mem_edgeSet]; exact hadj)))
      simp only [Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgePredOn,
        edgeMonoPred', Sym2.lift_mk, Finset.mem_univ, and_self, decide_true, decide_eq_true_eq,
        true_and]
      refine ⟨heG, ?_⟩
      by_contra hne_c
      apply heH'
      rw [SimpleGraph.between_adj]
      refine ⟨heG, ?_⟩
      cases hcu : c u <;> cases hcv : c v <;> simp_all [s]
  have hle := Finset.card_le_card hsub
  have hle' : (letI := Classical.decRel H.Adj; (G.edgeFinset \ H.edgeFinset).card) ≤
      bipDelOn G Finset.univ c := by
    unfold bipDelOn
    convert hle
  omega

lemma cliqueFree_comap {W : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3) (f : W → V) :
    (G.comap f).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
  rw [SimpleGraph.comap_adj] at hab hac hbc
  exact hcf {f a, f b, f c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

lemma cliqueFree_induce {G : SimpleGraph V} (hcf : G.CliqueFree 3) (S : Finset V) :
    (G.induce (S : Set V)).CliqueFree 3 :=
  cliqueFree_comap hcf Subtype.val

lemma card_edgesOn_eq_induce (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (edgesOn G S).card = (letI := Classical.decRel (G.induce (S : Set V)).Adj;
      (G.induce (S : Set V)).edgeFinset.card) := by
  letI : DecidableRel (G.induce (S : Set V)).Adj := Classical.decRel _
  refine Finset.card_bij
    (fun e he =>
      let u := Classical.choose (Quot.exists_rep e)
      let p : S × S := (⟨u.1, by
        have h := (Finset.mem_filter.mp he).2
        have hrep := Classical.choose_spec (Quot.exists_rep e)
        rw [← hrep] at h
        change edgePredOn S s(u.1, u.2) = true at h
        simp only [edgePredOn, Sym2.lift_mk, decide_eq_true_eq] at h
        exact h.1⟩,
       ⟨u.2, by
        have h := (Finset.mem_filter.mp he).2
        have hrep := Classical.choose_spec (Quot.exists_rep e)
        rw [← hrep] at h
        change edgePredOn S s(u.1, u.2) = true at h
        simp only [edgePredOn, Sym2.lift_mk, decide_eq_true_eq] at h
        exact h.2⟩)
      s(p.1, p.2))
    ?_ ?_ ?_
  · intro e he
    have he' := Finset.mem_filter.mp he
    have hrep := Classical.choose_spec (Quot.exists_rep e)
    dsimp only
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
    have hG := he'.1
    rw [← hrep] at hG
    have hG' := G.mem_edgeFinset.mp hG
    rw [SimpleGraph.mem_edgeSet] at hG'
    exact hG'
  · intro e₁ _ e₂ _ h
    have hrep1 := Classical.choose_spec (Quot.exists_rep e₁)
    have hrep2 := Classical.choose_spec (Quot.exists_rep e₂)
    have hsub : ∀ {a₁ b₁ a₂ b₂ : S}, s(a₁, b₁) = s(a₂, b₂) → s(a₁.1, b₁.1) = s(a₂.1, b₂.1) := by
      intro a₁ b₁ a₂ b₂ hs
      rw [Sym2.eq_iff] at hs ⊢
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · right; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    have hs := hsub h
    exact hrep1.symm.trans (hs.trans hrep2)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
      refine ⟨s(u.1, v.1), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (by rw [SimpleGraph.mem_edgeSet]; exact he), ?_⟩, ?_⟩
      · simp [edgePredOn]
      · have hrep := Classical.choose_spec (Quot.exists_rep s(u.1, v.1))
        let w := Classical.choose (Quot.exists_rep s(u.1, v.1))
        have hweq : s(w.1, w.2) = s(u.1, v.1) := hrep
        rw [Sym2.eq_iff] at hweq ⊢
        rcases hweq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
        · right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩

lemma degOn_eq_induce_degree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V}
    (hv : v ∈ S) :
    degOn G S v = (letI := Classical.decRel (G.induce (S : Set V)).Adj;
      (G.induce (S : Set V)).degree ⟨v, hv⟩) := by
  classical
  erw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
  · intro u hu
    rw [mem_neighborFinset, SimpleGraph.induce_adj]
    exact (Finset.mem_filter.mp hu).2
  · intro u₁ _ u₂ _ h
    exact congrArg Subtype.val h
  · intro u hu
    rw [mem_neighborFinset, SimpleGraph.induce_adj] at hu
    exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu⟩, Subtype.ext rfl⟩

lemma peel_step_edgesOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V}
    (hv : v ∈ S) :
    (edgesOn G S).card = (edgesOn G (S.erase v)).card + degOn G S v := by
  let E_rest := edgesOn G (S.erase v)
  let E_v := (S.filter (G.Adj v)).image (fun u => s(v, u))
  have hpart : edgesOn G S = E_rest ∪ E_v := by
    rw [Finset.ext_iff]
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [edgesOn, E_rest, E_v, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      simp only [G.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgePredOn, Sym2.lift_mk,
        decide_eq_true_eq, Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, ha, hb⟩
        by_cases hav : a = v
        · subst hav; right; exact ⟨b, ⟨hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hbv : b = v
          · subst hbv; right; exact ⟨a, ⟨ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
          · left; exact ⟨hab, ⟨hav, ha⟩, ⟨hbv, hb⟩⟩
      · rintro (⟨hab, ⟨_, ha⟩, ⟨_, hb⟩⟩ | ⟨u, ⟨hu, hvu⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact ⟨hab, ha, hb⟩
        · exact ⟨hvu, hv, hu⟩
        · exact ⟨hvu.symm, hu, hv⟩
  have hdisj : Disjoint E_rest E_v := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_image] at he2
    obtain ⟨u, _, rfl⟩ := he2
    simp only [E_rest, edgesOn, Finset.mem_filter, edgePredOn, Sym2.lift_mk,
      decide_eq_true_eq, Finset.mem_erase] at he1
    exact he1.2.1.1 rfl
  have hinj : Set.InjOn (fun u => s(v, u)) (S.filter (G.Adj v) : Set V) := by
    intro u₁ hu₁ u₂ hu₂ h
    simp only [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exfalso; exact G.loopless.irrefl v (h1 ▸ hu₂.2)
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
  rfl

lemma peel_step_minBipDelOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V}
    (hv : v ∈ S) :
    2 * minBipDelOn G S ≤ 2 * minBipDelOn G (S.erase v) + degOn G S v := by
  obtain ⟨c, hc⟩ := exists_eq_minBipDelOn G (S.erase v)
  have hupd : ∀ b : Bool,
      bipDelOn G S (Function.update c v b) =
        bipDelOn G (S.erase v) c + (S.filter (fun u => G.Adj v u ∧ c u = b)).card := by
    intro b
    let F_rest := G.edgeFinset.filter (fun e => edgePredOn (S.erase v) e = true ∧ edgeMonoPred' c e = true)
    let F_v := (S.filter (fun u => G.Adj v u ∧ c u = b)).image (fun u => s(v, u))
    have hpart : G.edgeFinset.filter (fun e => edgePredOn S e = true ∧
        edgeMonoPred' (Function.update c v b) e = true) = F_rest ∪ F_v := by
      rw [Finset.ext_iff]
      intro e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [F_rest, F_v, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        simp only [G.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgePredOn, edgeMonoPred',
          Sym2.lift_mk, decide_eq_true_eq, Finset.mem_erase, Sym2.eq_iff]
        constructor
        · rintro ⟨hxy, ⟨hx, hy⟩, hcxy⟩
          by_cases hxv : x = v
          · subst x
            have hyv : y ≠ v := (G.ne_of_adj hxy).symm
            simp only [Function.update_self, Function.update_of_ne hyv] at hcxy
            right; exact ⟨y, ⟨hy, hxy, hcxy.symm⟩, Or.inl ⟨rfl, rfl⟩⟩
          · by_cases hyv : y = v
            · subst y
              simp only [Function.update_self, Function.update_of_ne hxv] at hcxy
              right; exact ⟨x, ⟨hx, hxy.symm, hcxy⟩, Or.inr ⟨rfl, rfl⟩⟩
            · left
              simp only [Function.update_of_ne hxv, Function.update_of_ne hyv] at hcxy
              exact ⟨hxy, ⟨⟨hxv, hx⟩, ⟨hyv, hy⟩⟩, hcxy⟩
        · rintro (⟨hxy, ⟨⟨hxv, hx⟩, ⟨hyv, hy⟩⟩, hcxy⟩ | ⟨u, ⟨hu, hvu, hcu⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · refine ⟨hxy, ⟨hx, hy⟩, ?_⟩
            simpa [Function.update_of_ne hxv, Function.update_of_ne hyv] using hcxy
          · have huv : u ≠ v := (G.ne_of_adj hvu).symm
            refine ⟨hvu, ⟨hv, hu⟩, ?_⟩
            simp [Function.update_self, Function.update_of_ne huv, hcu]
          · have huv : u ≠ v := (G.ne_of_adj hvu).symm
            refine ⟨hvu.symm, ⟨hu, hv⟩, ?_⟩
            simp [Function.update_self, Function.update_of_ne huv, hcu]
    have hdisj : Disjoint F_rest F_v := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_image] at he2
      obtain ⟨u, _, rfl⟩ := he2
      simp only [F_rest, Finset.mem_filter, edgePredOn, Sym2.lift_mk,
        decide_eq_true_eq, Finset.mem_erase] at he1
      exact he1.2.1.1.1 rfl
    have hinj : Set.InjOn (fun u => s(v, u)) (S.filter (fun u => G.Adj v u ∧ c u = b) : Set V) := by
      intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso; exact G.loopless.irrefl v (h1 ▸ hu₂.2.1)
    change (G.edgeFinset.filter (fun e => edgePredOn S e = true ∧
      edgeMonoPred' (Function.update c v b) e = true)).card = _
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    rfl
  have ht := minBipDelOn_le G S (Function.update c v true)
  have hf := minBipDelOn_le G S (Function.update c v false)
  rw [hupd true, hc] at ht
  rw [hupd false, hc] at hf
  have hsum_deg :
      (S.filter (fun u => G.Adj v u ∧ c u = true)).card +
      (S.filter (fun u => G.Adj v u ∧ c u = false)).card = degOn G S v := by
    have h1 : S.filter (fun u => G.Adj v u ∧ c u = true) =
        (S.filter (G.Adj v)).filter (fun u => c u = true) := by
      ext u; simp [Finset.mem_filter, and_assoc]
    have h2 : S.filter (fun u => G.Adj v u ∧ c u = false) =
        (S.filter (G.Adj v)).filter (fun u => ¬ (c u = true)) := by
      ext u; simp [Finset.mem_filter, and_assoc]
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not (s := S.filter (G.Adj v)) (p := fun u => c u = true)
  omega

lemma degOn_mono {G : SimpleGraph V} [DecidableRel G.Adj] {S S' : Finset V} (hsub : S' ⊆ S) (v : V) :
    degOn G S' v ≤ degOn G S v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

lemma mantel_edgesOn_le (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (S : Finset V) : 4 * (edgesOn G S).card ≤ S.card ^ 2 := by
  letI : DecidableRel (G.induce (S : Set V)).Adj := Classical.decRel _
  rw [card_edgesOn_eq_induce]
  have h := mantel_edgeFinset_le (G.induce (S : Set V)) (cliqueFree_induce hcf S)
  rw [show Fintype.card (S : Set V) = S.card from Fintype.card_coe S] at h
  exact h

lemma minBipDelOn_le_induce_del (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {Hbip : SimpleGraph S} (hle : Hbip ≤ G.induce (S : Set V)) (hbip : Hbip.IsBipartite) :
    minBipDelOn G S ≤
      (letI := Classical.decRel (G.induce (S : Set V)).Adj;
       letI := Classical.decRel Hbip.Adj;
       ((G.induce (S : Set V)).edgeFinset \ Hbip.edgeFinset).card) := by
  classical
  obtain ⟨col⟩ := hbip
  let c : V → Bool := fun v => if hv : v ∈ S then decide (col ⟨v, hv⟩ = 0) else false
  refine (minBipDelOn_le G S c).trans ?_
  let F := G.edgeFinset.filter (fun e => edgePredOn S e = true ∧ edgeMonoPred' c e = true)
  let B := ((G.induce (S : Set V)).edgeFinset \ Hbip.edgeFinset)
  have hsub : F ⊆ B.image (Sym2.map Subtype.val) := by
    intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      simp only [edgePredOn, edgeMonoPred', Sym2.lift_mk, decide_eq_true_eq] at he
      obtain ⟨huv, ⟨hu, hv⟩, hcuv⟩ := he
      have hc' : col ⟨u, hu⟩ = col ⟨v, hv⟩ := by
        simp only [c, dif_pos hu, dif_pos hv] at hcuv
        have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
        rcases hfin2 (col ⟨u, hu⟩) with h1 | h1 <;> rcases hfin2 (col ⟨v, hv⟩) with h2 | h2 <;>
          simp_all
      have hnHbip : ¬ Hbip.Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun hadj => col.valid hadj hc'
      refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
      · erw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
        exact huv
      · intro hm
        apply hnHbip
        erw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hm
        exact hm
  change F.card ≤ _
  calc
    F.card ≤ (B.image (Sym2.map Subtype.val)).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ = _ := by convert rfl

lemma exists_bipartite_del_on_le_half (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * minBipDelOn G S ≤ (edgesOn G S).card := by
  classical
  obtain ⟨Hbip, hle, hbip, hdel⟩ := exists_bipartite_del_le_half (G.induce (S : Set V))
  have hmin := minBipDelOn_le_induce_del G S hle hbip
  rw [card_edgesOn_eq_induce]
  have hmin' : minBipDelOn G S ≤
      ((G.induce (S : Set V)).edgeFinset \ (letI := Classical.decRel Hbip.Adj; Hbip.edgeFinset)).card := by
    convert hmin
  have hdel' : 2 * ((G.induce (S : Set V)).edgeFinset \ (letI := Classical.decRel Hbip.Adj; Hbip.edgeFinset)).card ≤
      (letI := Classical.decRel (G.induce (S : Set V)).Adj; (G.induce (S : Set V)).edgeFinset.card) := by
    convert hdel
  omega

end SubsetCut

section Blowup

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma two_mul_card_eq_ordered_sum (F : Finset (Sym2 V))
    (hoff : ∀ a : V, s(a, a) ∉ F) :
    2 * F.card = ∑ u : V, ∑ v : V, if s(u, v) ∈ F then 1 else 0 := by
  classical
  let T : Finset (V × V) := Finset.univ.filter (fun p => s(p.1, p.2) ∈ F)
  have hT_eq : T.card = ∑ u : V, ∑ v : V, if s(u, v) ∈ F then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have hfib : T.card = ∑ e ∈ F, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2))
      (s := T) (t := F) (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        intro h; subst h; exact hoff u he
      have hset : T.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext p
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
        constructor
        · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · left; exact ⟨h1, h2⟩
          · right; exact ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨by rw [h1, h2]; exact he, Or.inl ⟨h1, h2⟩⟩
          · exact ⟨by rw [h1, h2, Sym2.eq_swap]; exact he, Or.inr ⟨h1, h2⟩⟩
      rw [hset, Finset.card_pair (by intro h; exact huv (congrArg Prod.fst h))]
  rw [← hT_eq, hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private def monoOrdered (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : ℕ :=
  ∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then 1 else 0

private lemma two_mul_bipDelOn_univ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    2 * bipDelOn G Finset.univ c = monoOrdered G c := by
  classical
  let F := G.edgeFinset.filter (fun e => edgePredOn Finset.univ e = true ∧ edgeMonoPred' c e = true)
  have hoff : ∀ a : V, s(a, a) ∉ F := by
    intro a ha
    rw [Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_edgeSet] at ha
    exact G.loopless.irrefl a ha.1
  have h1 := two_mul_card_eq_ordered_sum F hoff
  change 2 * F.card = monoOrdered G c
  rw [h1]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [F, Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgePredOn,
    edgeMonoPred', Sym2.lift_mk, Finset.mem_univ, and_self, decide_true, decide_eq_true_eq,
    true_and]

theorem blowup_minBipDelOn (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ) :
    let W := V × Fin M
    let G' : SimpleGraph W := G.comap Prod.fst
    M ^ 2 * minBipDelOn G Finset.univ ≤
      (letI := Classical.decRel G'.Adj; minBipDelOn G' Finset.univ) := by
  classical
  intro W G'
  by_cases hM : M = 0
  · subst hM; simp
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  let j0 : Fin M := ⟨0, hMpos⟩
  let pairCnt : (W → Bool) → V → V → ℕ := fun c u v =>
    if G.Adj u v then ∑ j : Fin M, ∑ k : Fin M, if c (u, j) = c (v, k) then 1 else 0 else 0
  have hmono_eq' : ∀ c : W → Bool, monoOrdered G' c = ∑ u : V, ∑ v : V, pairCnt c u v := by
    intro c
    dsimp only [W]
    simp only [monoOrdered, Fintype.sum_prod_type, SimpleGraph.comap_adj]
    calc
      ∑ u : V, ∑ j : Fin M, ∑ v : V, ∑ k : Fin M,
          (if G.Adj u v ∧ c (u, j) = c (v, k) then 1 else 0)
          = ∑ u : V, ∑ v : V, ∑ j : Fin M, ∑ k : Fin M,
              (if G.Adj u v ∧ c (u, j) = c (v, k) then 1 else 0) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, pairCnt c u v := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            by_cases huv : G.Adj u v <;> simp [pairCnt, huv]
  have hstep : ∀ (c : W → Bool) (v₀ : V),
      ∃ b : Bool, monoOrdered G' (fun p => if p.1 = v₀ then b else c p) ≤ monoOrdered G' c := by
    intro c v₀
    let cnt : V → Bool → ℕ := fun u b => (Finset.univ.filter (fun j : Fin M => c (u, j) = b)).card
    have hcnt_sum : ∀ u : V, cnt u true + cnt u false = M := by
      intro u
      have h1 : Finset.univ.filter (fun j : Fin M => c (u, j) = false) =
          Finset.univ.filter (fun j : Fin M => ¬ (c (u, j) = true)) := by
        ext j; simp
      dsimp only [cnt]
      rw [h1]
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin M))) (p := fun j => c (u, j) = true)
    have hpair_eq : ∀ (c₁ : W → Bool) (u v : V),
        pairCnt c₁ u v = if G.Adj u v then
          (Finset.univ.filter (fun j : Fin M => c₁ (u, j) = true)).card *
            (Finset.univ.filter (fun k : Fin M => c₁ (v, k) = true)).card +
          (Finset.univ.filter (fun j : Fin M => c₁ (u, j) = false)).card *
            (Finset.univ.filter (fun k : Fin M => c₁ (v, k) = false)).card
        else 0 := by
      intro c₁ u v
      by_cases huv : G.Adj u v
      · simp only [pairCnt, huv, ↓reduceIte]
        have hsplit : ∀ j k : Fin M,
            (if c₁ (u, j) = c₁ (v, k) then (1 : ℕ) else 0) =
              (if c₁ (u, j) = true ∧ c₁ (v, k) = true then 1 else 0) +
              (if c₁ (u, j) = false ∧ c₁ (v, k) = false then 1 else 0) := by
          intro j k
          cases h1 : c₁ (u, j) <;> cases h2 : c₁ (v, k) <;> simp
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hprod : ∀ b : Bool,
            (∑ j : Fin M, ∑ k : Fin M, if c₁ (u, j) = b ∧ c₁ (v, k) = b then (1 : ℕ) else 0) =
              (Finset.univ.filter (fun j : Fin M => c₁ (u, j) = b)).card *
                (Finset.univ.filter (fun k : Fin M => c₁ (v, k) = b)).card := by
          intro b
          calc
            ∑ j : Fin M, ∑ k : Fin M, (if c₁ (u, j) = b ∧ c₁ (v, k) = b then (1 : ℕ) else 0)
                = ∑ j : Fin M, if c₁ (u, j) = b then
                    (Finset.univ.filter (fun k : Fin M => c₁ (v, k) = b)).card else 0 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hj : c₁ (u, j) = b
                  · simp only [hj, ↓reduceIte, true_and]; rw [Finset.card_filter]
                  · simp [hj]
            _ = _ := by
                  rw [← Finset.sum_filter]
                  simp [Finset.sum_const, smul_eq_mul]
        rw [hprod true, hprod false]
      · simp [pairCnt, huv]
    let A := ∑ v : V, if G.Adj v₀ v then cnt v true else 0
    let B := ∑ v : V, if G.Adj v₀ v then cnt v false else 0
    let pick : Bool := decide (A ≤ B)
    refine ⟨pick, ?_⟩
    let c₁ : W → Bool := fun p => if p.1 = v₀ then pick else c p
    rw [hmono_eq' c₁, hmono_eq' c]
    -- Split `∑ u, ∑ v` into `(u ≠ v₀ ∧ v ≠ v₀)`, `(u = v₀)`, `(v = v₀)` (note `(v₀, v₀)` is 0)!
    have hsplit_sum : ∀ f : V → V → ℕ, (∀ v, f v₀ v = f v v₀) → f v₀ v₀ = 0 →
        (∑ u : V, ∑ v : V, f u v) =
          (∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, f u v) +
            2 * ∑ v ∈ Finset.univ.erase v₀, f v₀ v := by
      intro f hsym hdiag
      have h1 : ∀ u : V, (∑ v : V, f u v) = (∑ v ∈ Finset.univ.erase v₀, f u v) + f u v₀ := by
        intro u
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v₀)]
      simp_rw [h1, Finset.sum_add_distrib]
      rw [← Finset.sum_erase_add Finset.univ (fun u => ∑ v ∈ Finset.univ.erase v₀, f u v) (Finset.mem_univ v₀),
          ← Finset.sum_erase_add Finset.univ (fun u => f u v₀) (Finset.mem_univ v₀)]
      have h2 : ∑ v ∈ Finset.univ.erase v₀, f v₀ v = ∑ u ∈ Finset.univ.erase v₀, f u v₀ :=
        Finset.sum_congr rfl fun u _ => hsym u
      rw [h2, hdiag]
      ring
    have hsym_c : ∀ u v, pairCnt c u v = pairCnt c v u := by
      intro u v
      rw [hpair_eq, hpair_eq]
      by_cases huv : G.Adj u v
      · have hvu : G.Adj v u := huv.symm
        simp [huv, hvu, mul_comm]
      · have hvu : ¬ G.Adj v u := fun h => huv h.symm
        simp [huv, hvu]
    have hsym_c1 : ∀ u v, pairCnt c₁ u v = pairCnt c₁ v u := by
      intro u v
      rw [hpair_eq, hpair_eq]
      by_cases huv : G.Adj u v
      · have hvu : G.Adj v u := huv.symm
        simp [huv, hvu, mul_comm]
      · have hvu : ¬ G.Adj v u := fun h => huv h.symm
        simp [huv, hvu]
    have hdiag_c : pairCnt c v₀ v₀ = 0 := by simp [pairCnt, G.loopless.irrefl v₀]
    have hdiag_c1 : pairCnt c₁ v₀ v₀ = 0 := by simp [pairCnt, G.loopless.irrefl v₀]
    rw [hsplit_sum (pairCnt c₁) (hsym_c1 v₀) hdiag_c1, hsplit_sum (pairCnt c) (hsym_c v₀) hdiag_c]
    have hrest : (∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, pairCnt c₁ u v) =
        ∑ u ∈ Finset.univ.erase v₀, ∑ v ∈ Finset.univ.erase v₀, pairCnt c u v := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      have hu' : u ≠ v₀ := (Finset.mem_erase.mp hu).1
      have hv' : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      simp only [pairCnt, c₁, hu', hv', ↓reduceIte]
    rw [hrest]
    have hrow_c : (∑ v ∈ Finset.univ.erase v₀, pairCnt c v₀ v) = cnt v₀ true * A + cnt v₀ false * B := by
      have hsub : ∀ v ∈ Finset.univ.erase v₀, pairCnt c v₀ v =
          cnt v₀ true * (if G.Adj v₀ v then cnt v true else 0) +
          cnt v₀ false * (if G.Adj v₀ v then cnt v false else 0) := by
        intro v _
        rw [hpair_eq]
        by_cases hv : G.Adj v₀ v
        · simp [hv, cnt]
        · simp [hv]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hA : (∑ v ∈ Finset.univ.erase v₀, if G.Adj v₀ v then cnt v true else 0) = A := by
        dsimp only [A]
        rw [← Finset.sum_erase_add _ (fun v => if G.Adj v₀ v then cnt v true else 0) (Finset.mem_univ v₀)]
        simp [G.loopless.irrefl v₀]
      have hB : (∑ v ∈ Finset.univ.erase v₀, if G.Adj v₀ v then cnt v false else 0) = B := by
        dsimp only [B]
        rw [← Finset.sum_erase_add _ (fun v => if G.Adj v₀ v then cnt v false else 0) (Finset.mem_univ v₀)]
        simp [G.loopless.irrefl v₀]
      rw [hA, hB]
    have hrow_c1 : (∑ v ∈ Finset.univ.erase v₀, pairCnt c₁ v₀ v) =
        (if pick = true then M * A else M * B) := by
      have hsub : ∀ v ∈ Finset.univ.erase v₀, pairCnt c₁ v₀ v =
          (if pick = true then M else 0) * (if G.Adj v₀ v then cnt v true else 0) +
          (if pick = false then M else 0) * (if G.Adj v₀ v then cnt v false else 0) := by
        intro v hv
        have hv' : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        rw [hpair_eq]
        by_cases hadj : G.Adj v₀ v
        · cases hpick : pick <;> simp [c₁, hadj, hv', hpick, cnt]
        · simp [hadj]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hA : (∑ v ∈ Finset.univ.erase v₀, if G.Adj v₀ v then cnt v true else 0) = A := by
        dsimp only [A]
        rw [← Finset.sum_erase_add _ (fun v => if G.Adj v₀ v then cnt v true else 0) (Finset.mem_univ v₀)]
        simp [G.loopless.irrefl v₀]
      have hB : (∑ v ∈ Finset.univ.erase v₀, if G.Adj v₀ v then cnt v false else 0) = B := by
        dsimp only [B]
        rw [← Finset.sum_erase_add _ (fun v => if G.Adj v₀ v then cnt v false else 0) (Finset.mem_univ v₀)]
        simp [G.loopless.irrefl v₀]
      rw [hA, hB]
      cases hpick : pick <;> simp
    rw [hrow_c, hrow_c1]
    have hcm := hcnt_sum v₀
    by_cases hAB : A ≤ B
    · have hpick : pick = true := by simp [pick, hAB]
      rw [hpick]; simp only [↓reduceIte]
      nlinarith
    · have hBA : B ≤ A := le_of_not_ge hAB
      have hpick : pick = false := by simp [pick, hAB]
      rw [hpick]; simp only [Bool.false_eq_true, ↓reduceIte]
      nlinarith
  obtain ⟨c', hc'⟩ := exists_eq_minBipDelOn G' Finset.univ
  have hflat : ∀ T : Finset V, ∃ c : W → Bool,
      monoOrdered G' c ≤ monoOrdered G' c' ∧
      ∀ v ∈ T, ∀ j : Fin M, c (v, j) = c (v, j0) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨c', le_rfl, by simp⟩
    | @insert v₀ T hv₀ ih =>
      obtain ⟨c, hle, hconst⟩ := ih
      obtain ⟨b, hb⟩ := hstep c v₀
      refine ⟨fun p => if p.1 = v₀ then b else c p, hb.trans hle, ?_⟩
      intro v hv j
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hvT
      · simp
      · have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hvT)
        simp [hne, hconst v hvT j]
  obtain ⟨c, hmono_le, hconst⟩ := hflat Finset.univ
  let c₀ : V → Bool := fun v => c (v, j0)
  have hfact : monoOrdered G' c = M ^ 2 * monoOrdered G c₀ := by
    rw [hmono_eq' c]
    have hpt : ∀ u v : V, pairCnt c u v = M ^ 2 * (if G.Adj u v ∧ c₀ u = c₀ v then 1 else 0) := by
      intro u v
      by_cases huv : G.Adj u v
      · simp only [pairCnt, huv, ↓reduceIte, true_and]
        have hconst_uv : ∀ j k : Fin M, c (u, j) = c (v, k) ↔ c₀ u = c₀ v := fun j k => by
          rw [hconst u (Finset.mem_univ u) j, hconst v (Finset.mem_univ v) k]
        by_cases hcuv : c₀ u = c₀ v
        · simp [hcuv, hconst_uv, sq]
        · simp [hcuv, hconst_uv]
      · simp [pairCnt, huv]
    simp_rw [hpt, ← Finset.mul_sum]
    rfl
  have hdel_c0 : 2 * minBipDelOn G Finset.univ ≤ monoOrdered G c₀ := by
    rw [← two_mul_bipDelOn_univ]
    exact Nat.mul_le_mul_left 2 (minBipDelOn_le G Finset.univ c₀)
  have hdel_c' : monoOrdered G' c' = 2 * minBipDelOn G' Finset.univ := by
    rw [← two_mul_bipDelOn_univ, hc']
  have hmul : 2 * (M ^ 2 * minBipDelOn G Finset.univ) ≤ 2 * minBipDelOn G' Finset.univ := by
    calc
      2 * (M ^ 2 * minBipDelOn G Finset.univ) = M ^ 2 * (2 * minBipDelOn G Finset.univ) := by ring
      _ ≤ M ^ 2 * monoOrdered G c₀ := Nat.mul_le_mul_left _ hdel_c0
      _ = monoOrdered G' c := hfact.symm
      _ ≤ monoOrdered G' c' := hmono_le
      _ = 2 * minBipDelOn G' Finset.univ := hdel_c'
  have hmul' : M ^ 2 * minBipDelOn G Finset.univ ≤ minBipDelOn G' Finset.univ := by omega
  convert hmul'

end Blowup

section Stage1Peel

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem stage1_peel (H : SimpleGraph W) [DecidableRel H.Adj] (hcf : H.CliqueFree 3)
    {M : ℕ} (hM : 1000000 ≤ M) (S₀ : Finset W)
    (hexcess : S₀.card ^ 2 + 25 * M ^ 2 ≤ 25 * minBipDelOn H S₀) :
    ∃ S : Finset W, S ⊆ S₀ ∧ 2 * M ≤ S.card ∧
      S.card ^ 2 + 25 * M ^ 2 ≤ 25 * minBipDelOn H S ∧
      ∀ v ∈ S, 15999 * S.card < 100000 * degOn H S v := by
  classical
  have aux : ∀ k : ℕ, ∀ S : Finset W, S.card = k → S ⊆ S₀ →
      S.card ^ 2 + 25 * M ^ 2 ≤ 25 * minBipDelOn H S →
      ∃ S' : Finset W, S' ⊆ S₀ ∧ 2 * M ≤ S'.card ∧
        S'.card ^ 2 + 25 * M ^ 2 ≤ 25 * minBipDelOn H S' ∧
        ∀ v ∈ S', 15999 * S'.card < 100000 * degOn H S' v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro S hk hsub hex
      have hM_card : 2 * M ≤ S.card := by
        have hhalf := exists_bipartite_del_on_le_half H S
        have hman := mantel_edgesOn_le H hcf S
        have hle : 100 * M ^ 2 ≤ 21 * S.card ^ 2 := by nlinarith
        by_contra hlt
        have hlt' : S.card + 1 ≤ 2 * M := by omega
        have hsq : S.card ^ 2 < 4 * M ^ 2 := by nlinarith
        nlinarith
      by_cases hgood : ∀ v ∈ S, 15999 * S.card < 100000 * degOn H S v
      · exact ⟨S, hsub, hM_card, hex, hgood⟩
      · push_neg at hgood
        obtain ⟨v, hv, hdeg⟩ := hgood
        let S' := S.erase v
        have hS'card : S'.card < k := by
          rw [← hk]
          exact Finset.card_erase_lt_of_mem hv
        have hpeel := peel_step_minBipDelOn H S hv
        have hS'eq : S'.card + 1 = S.card := Finset.card_erase_add_one hv
        have h8000 : 8000 ≤ S.card := by omega
        have h25deg : 25 * degOn H S v ≤ 4 * S.card - 2 := by omega
        have hex' : S'.card ^ 2 + 25 * M ^ 2 ≤ 25 * minBipDelOn H S' := by
          have h1 : 2 * (S.card ^ 2 + 25 * M ^ 2) ≤ 50 * minBipDelOn H S := by omega
          have h2 : 50 * minBipDelOn H S ≤ 50 * minBipDelOn H S' + 25 * degOn H S v := by
            have hp25 := Nat.mul_le_mul_left 25 hpeel
            dsimp only [S']
            omega
          have hS'z : (S'.card : ℤ) = (S.card : ℤ) - 1 := by
            zify at hS'eq ⊢
            omega
          have h3 : (2 : ℤ) * (S'.card : ℤ) ^ 2 = 2 * (S.card : ℤ) ^ 2 - 4 * S.card + 2 := by
            rw [hS'z]; ring
          zify at h1 h2 ⊢
          linarith [h1, h2, h3, show (25 : ℤ) * (degOn H S v : ℤ) ≤ 4 * (S.card : ℤ) - 2 by
            zify [show 2 ≤ 4 * S.card by omega] at h25deg; exact h25deg]
        exact ih S'.card hS'card S' rfl ((Finset.erase_subset v S).trans hsub) hex'
  exact aux S₀.card S₀ rfl Subset.rfl hexcess

end Stage1Peel

section Stage2Algebra

private lemma zmod5_sum {M : Type*} [AddCommMonoid M] (g : ZMod 5 → M) :
    (∑ i : ZMod 5, g i) = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  abel

lemma sum_pair_le_of_min_pair_ge (x : ZMod 5 → ℚ) (hx_nonneg : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i : ZMod 5, x i = 1) (c : ℚ) (hc0 : 0 ≤ c) (hc_ub : c ≤ 3 / 1000)
    (hmin : ∀ i : ZMod 5, 1 / 25 - c ≤ x i * x (i + 1)) :
    ∑ i : ZMod 5, x i * x (i + 1) ≤ 1 / 5 + ((51 / 10) * c) ^ 2 := by
  let M : ℚ := (51 / 10) * c
  let Z : ZMod 5 → ℚ := fun i => x i - 1 / 5
  let S : ZMod 5 → ℚ := fun i => Z i + Z (i + 1) + M
  have hS_nonneg : ∀ i : ZMod 5, 0 ≤ S i := by
    intro i
    have h25M_pos : 0 < 2 / 5 - M := by dsimp [M]; linarith
    have hsq_M : (2 / 5 - M) ^ 2 ≤ 4 / 25 - 4 * c := by
      dsimp [M]
      nlinarith
    have hsq_x : 4 / 25 - 4 * c ≤ (x i + x (i + 1)) ^ 2 := by
      have hi := hmin i
      nlinarith [sq_nonneg (x i - x (i + 1))]
    have hsum_nn : 0 ≤ x i + x (i + 1) := add_nonneg (hx_nonneg i) (hx_nonneg (i + 1))
    have hdiff : (2 / 5 - M) ≤ x i + x (i + 1) := by
      nlinarith
    dsimp [S, Z]
    linarith
  have hx5 : x 0 + x 1 + x 2 + x 3 + x 4 = 1 := by
    rw [zmod5_sum] at hx_sum
    exact hx_sum
  have hZ5 : Z 0 + Z 1 + Z 2 + Z 3 + Z 4 = 0 := by
    dsimp [Z]; linarith
  have hsum_x : ∑ i : ZMod 5, x i * x (i + 1) =
      x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0 := by
    rw [zmod5_sum]
    have h4 : (4 : ZMod 5) + 1 = 0 := by decide
    have h01 : (0 : ZMod 5) + 1 = 1 := by decide
    have h12 : (1 : ZMod 5) + 1 = 2 := by decide
    have h23 : (2 : ZMod 5) + 1 = 3 := by decide
    have h34 : (3 : ZMod 5) + 1 = 4 := by decide
    simp [h01, h12, h23, h34, h4]
  have hsum_Z : ∑ i : ZMod 5, Z i * Z (i + 1) =
      Z 0 * Z 1 + Z 1 * Z 2 + Z 2 * Z 3 + Z 3 * Z 4 + Z 4 * Z 0 := by
    rw [zmod5_sum]
    have h4 : (4 : ZMod 5) + 1 = 0 := by decide
    have h01 : (0 : ZMod 5) + 1 = 1 := by decide
    have h12 : (1 : ZMod 5) + 1 = 2 := by decide
    have h23 : (2 : ZMod 5) + 1 = 3 := by decide
    have h34 : (3 : ZMod 5) + 1 = 4 := by decide
    simp [h01, h12, h23, h34, h4]
  have hshift_eq : ∑ i : ZMod 5, x i * x (i + 1) = 1 / 5 + ∑ i : ZMod 5, Z i * Z (i + 1) := by
    rw [hsum_x, hsum_Z]
    dsimp [Z]
    linear_combination (2 / 5) * hx5
  have hS0 : S 0 = Z 0 + Z 1 + M := rfl
  have hS1 : S 1 = Z 1 + Z 2 + M := rfl
  have hS2 : S 2 = Z 2 + Z 3 + M := rfl
  have hS3 : S 3 = Z 3 + Z 4 + M := rfl
  have hS4 : S 4 = Z 4 + Z 0 + M := by
    have h4 : (4 : ZMod 5) + 1 = 0 := by decide
    dsimp [S]; rw [h4]
  have hM_id : 25 * (M ^ 2 - (Z 0 * Z 1 + Z 1 * Z 2 + Z 2 * Z 3 + Z 3 * Z 4 + Z 4 * Z 0)) =
      (3 / 2) * (
        (2 * S 0 - 2 * S 1 - 2 * S 4 + S 2 + S 3) ^ 2 +
        (2 * S 1 - 2 * S 2 - 2 * S 0 + S 3 + S 4) ^ 2 +
        (2 * S 2 - 2 * S 3 - 2 * S 1 + S 4 + S 0) ^ 2 +
        (2 * S 3 - 2 * S 4 - 2 * S 2 + S 0 + S 1) ^ 2 +
        (2 * S 4 - 2 * S 0 - 2 * S 3 + S 1 + S 2) ^ 2) +
      5 * (S 0 * S 2 + S 1 * S 3 + S 2 * S 4 + S 3 * S 0 + S 4 * S 1) := by
    rw [hS0, hS1, hS2, hS3, hS4]
    linear_combination (-20 * M - 9 * (Z 0 + Z 1 + Z 2 + Z 3 + Z 4)) * hZ5
  have hS_nn0 : 0 ≤ S 0 := hS_nonneg 0
  have hS_nn1 : 0 ≤ S 1 := hS_nonneg 1
  have hS_nn2 : 0 ≤ S 2 := hS_nonneg 2
  have hS_nn3 : 0 ≤ S 3 := hS_nonneg 3
  have hS_nn4 : 0 ≤ S 4 := hS_nonneg 4
  have hpos : 0 ≤ 25 * (M ^ 2 - (Z 0 * Z 1 + Z 1 * Z 2 + Z 2 * Z 3 + Z 3 * Z 4 + Z 4 * Z 0)) := by
    rw [hM_id]
    positivity
  rw [hshift_eq, hsum_Z]
  dsimp [M] at hpos ⊢
  linarith [hpos]

private lemma five_cut_deg_bound_zero4 (a b c e : ℕ) :
    min (a + b + e) c + min (b + c) (e + a) + min (c + e + a) b +
      min (e + b) (a + c) + min (a + c) (b + e) ≤
      a + b + c + e + 2 * (min a b + min b c + min c e) := by
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : c ≤ e
  · have ha : min a b = a := min_eq_left h1
    have hb : min b c = b := min_eq_left h2
    have hc : min c e = c := min_eq_left h3
    rw [ha, hb, hc]
    have m0 : min (a + b + e) c ≤ a + b + e := min_le_left _ _
    have m1 : min (b + c) (e + a) ≤ b + c := min_le_left _ _
    have m2 : min (c + e + a) b ≤ b := min_le_right _ _
    have m3 : min (e + b) (a + c) ≤ a + c := min_le_right _ _
    have m4 : min (a + c) (b + e) ≤ a + c := min_le_left _ _
    omega
  · have ha : min a b = a := min_eq_left h1
    have hb : min b c = b := min_eq_left h2
    have hc : min c e = e := min_eq_right (le_of_not_ge h3)
    rw [ha, hb, hc]
    have m0 : min (a + b + e) c ≤ c := min_le_right _ _
    have m1 : min (b + c) (e + a) ≤ e + a := min_le_right _ _
    have m2 : min (c + e + a) b ≤ b := min_le_right _ _
    have m3 : min (e + b) (a + c) ≤ e + b := min_le_left _ _
    have m4 : min (a + c) (b + e) ≤ b + e := min_le_right _ _
    omega
  · have ha : min a b = a := min_eq_left h1
    have hb : min b c = c := min_eq_right (le_of_not_ge h2)
    have hc : min c e = c := min_eq_left h3
    rw [ha, hb, hc]
    have m0 : min (a + b + e) c ≤ c := min_le_right _ _
    have m1 : min (b + c) (e + a) ≤ b + c := min_le_left _ _
    have m2 : min (c + e + a) b ≤ c + e + a := min_le_left _ _
    have m3 : min (e + b) (a + c) ≤ a + c := min_le_right _ _
    have m4 : min (a + c) (b + e) ≤ a + c := min_le_left _ _
    omega
  · have ha : min a b = a := min_eq_left h1
    have hb : min b c = c := min_eq_right (le_of_not_ge h2)
    have hc : min c e = e := min_eq_right (le_of_not_ge h3)
    rw [ha, hb, hc]
    have m0 : min (a + b + e) c ≤ c := min_le_right _ _
    have m1 : min (b + c) (e + a) ≤ e + a := min_le_right _ _
    have m2 : min (c + e + a) b ≤ b := min_le_right _ _
    have m3 : min (e + b) (a + c) ≤ a + c := min_le_right _ _
    have m4 : min (a + c) (b + e) ≤ a + c := min_le_left _ _
    omega
  · have ha : min a b = b := min_eq_right (le_of_not_ge h1)
    have hb : min b c = b := min_eq_left h2
    have hc : min c e = c := min_eq_left h3
    rw [ha, hb, hc]
    have m0 : min (a + b + e) c ≤ c := min_le_right _ _
    have m1 : min (b + c) (e + a) ≤ b + c := min_le_left _ _
    have m2 : min (c + e + a) b ≤ b := min_le_right _ _
    by_cases h34 : e + b ≤ a + c
    · have m3 : min (e + b) (a + c) ≤ e + b := min_le_left _ _
      have m4 : min (a + c) (b + e) ≤ b + e := min_le_right _ _
      omega
    · have m3 : min (e + b) (a + c) ≤ a + c := min_le_right _ _
      have m4 : min (a + c) (b + e) ≤ a + c := min_le_left _ _
      omega
  · have ha : min a b = b := min_eq_right (le_of_not_ge h1)
    have hb : min b c = b := min_eq_left h2
    have hc : min c e = e := min_eq_right (le_of_not_ge h3)
    rw [ha, hb, hc]
    have m0 : min (a + b + e) c ≤ a + b + e := min_le_left _ _
    have m1 : min (b + c) (e + a) ≤ b + c := min_le_left _ _
    have m2 : min (c + e + a) b ≤ b := min_le_right _ _
    have m3 : min (e + b) (a + c) ≤ e + b := min_le_left _ _
    have m4 : min (a + c) (b + e) ≤ b + e := min_le_right _ _
    omega
  · have ha : min a b = b := min_eq_right (le_of_not_ge h1)
    have hb : min b c = c := min_eq_right (le_of_not_ge h2)
    have hc : min c e = c := min_eq_left h3
    rw [ha, hb, hc]
    have m0 : min (a + b + e) c ≤ c := min_le_right _ _
    have m1 : min (b + c) (e + a) ≤ b + c := min_le_left _ _
    have m2 : min (c + e + a) b ≤ b := min_le_right _ _
    by_cases h34 : e + b ≤ a + c
    · have m3 : min (e + b) (a + c) ≤ e + b := min_le_left _ _
      have m4 : min (a + c) (b + e) ≤ b + e := min_le_right _ _
      omega
    · have m3 : min (e + b) (a + c) ≤ a + c := min_le_right _ _
      have m4 : min (a + c) (b + e) ≤ a + c := min_le_left _ _
      omega
  · have ha : min a b = b := min_eq_right (le_of_not_ge h1)
    have hb : min b c = c := min_eq_right (le_of_not_ge h2)
    have hc : min c e = e := min_eq_right (le_of_not_ge h3)
    rw [ha, hb, hc]
    have m0 : min (a + b + e) c ≤ c := min_le_right _ _
    have m1 : min (b + c) (e + a) ≤ b + c := min_le_left _ _
    have m2 : min (c + e + a) b ≤ c + e + a := min_le_left _ _
    have m3 : min (e + b) (a + c) ≤ e + b := min_le_left _ _
    have m4 : min (a + c) (b + e) ≤ b + e := min_le_right _ _
    omega

lemma five_cut_deg_bound (d : ZMod 5 → ℕ) :
    ∑ j : ZMod 5, min (d j + d (j + 1) + d (j + 3)) (d (j + 2) + d (j + 4)) ≤
      (∑ i : ZMod 5, d i) + 2 * ∑ i : ZMod 5, min (d i) (d (i + 1)) := by
  obtain ⟨r, -, hr⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod 5)) d
    ⟨0, Finset.mem_univ _⟩
  let t := d r
  let sh := r + 1
  let d' : ZMod 5 → ℕ := fun i => d (i + sh) - t
  have hsh4 : (4 : ZMod 5) + sh = r := by
    dsimp [sh]
    calc
      (4 : ZMod 5) + (r + 1) = r + ((4 : ZMod 5) + 1) := by ring
      _ = r + 0 := by rw [show (4 : ZMod 5) + 1 = 0 by decide]
      _ = r := by ring
  have hd'4 : d' 4 = 0 := by
    dsimp [d', t]; rw [hsh4, Nat.sub_self]
  have hd_eq : ∀ i : ZMod 5, d (i + sh) = d' i + t := fun i =>
    (Nat.sub_add_cancel (hr (i + sh) (Finset.mem_univ _))).symm
  have hLHS_shift :
      (∑ j : ZMod 5, min (d j + d (j + 1) + d (j + 3)) (d (j + 2) + d (j + 4))) =
        ∑ j : ZMod 5, min (d (j + sh) + d (j + 1 + sh) + d (j + 3 + sh))
          (d (j + 2 + sh) + d (j + 4 + sh)) := by
    refine (Fintype.sum_equiv (Equiv.addRight sh) _ _ fun j => ?_).symm
    change min (d (j + sh) + d (j + 1 + sh) + d (j + 3 + sh)) (d (j + 2 + sh) + d (j + 4 + sh)) =
      min (d (j + sh) + d (j + sh + 1) + d (j + sh + 3)) (d (j + sh + 2) + d (j + sh + 4))
    simp only [show j + sh + 1 = j + 1 + sh by ring,
      show j + sh + 2 = j + 2 + sh by ring,
      show j + sh + 3 = j + 3 + sh by ring,
      show j + sh + 4 = j + 4 + sh by ring]
  have hLHS_le :
      (∑ j : ZMod 5, min (d j + d (j + 1) + d (j + 3)) (d (j + 2) + d (j + 4))) ≤
        (∑ j : ZMod 5, min (d' j + d' (j + 1) + d' (j + 3)) (d' (j + 2) + d' (j + 4))) + 15 * t := by
    rw [hLHS_shift]
    have hpt : ∀ j : ZMod 5,
        min (d (j + sh) + d (j + 1 + sh) + d (j + 3 + sh)) (d (j + 2 + sh) + d (j + 4 + sh)) ≤
          min (d' j + d' (j + 1) + d' (j + 3)) (d' (j + 2) + d' (j + 4)) + 3 * t := by
      intro j
      rw [hd_eq j, hd_eq (j + 1), hd_eq (j + 3), hd_eq (j + 2), hd_eq (j + 4)]
      omega
    calc
      ∑ j : ZMod 5, min (d (j + sh) + d (j + 1 + sh) + d (j + 3 + sh))
          (d (j + 2 + sh) + d (j + 4 + sh))
          ≤ ∑ j : ZMod 5, (min (d' j + d' (j + 1) + d' (j + 3)) (d' (j + 2) + d' (j + 4)) + 3 * t) :=
            Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ j : ZMod 5, min (d' j + d' (j + 1) + d' (j + 3)) (d' (j + 2) + d' (j + 4))) + 15 * t := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
            ring
  have hRHS1 : (∑ i : ZMod 5, d i) = (∑ i : ZMod 5, d' i) + 5 * t := by
    calc
      (∑ i : ZMod 5, d i) = ∑ i : ZMod 5, d (i + sh) :=
        (Fintype.sum_equiv (Equiv.addRight sh) _ _ fun _ => rfl).symm
      _ = ∑ i : ZMod 5, (d' i + t) := by
          refine Finset.sum_congr rfl fun i _ => hd_eq i
      _ = (∑ i : ZMod 5, d' i) + 5 * t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hRHS2 : (∑ i : ZMod 5, min (d i) (d (i + 1))) =
      (∑ i : ZMod 5, min (d' i) (d' (i + 1))) + 5 * t := by
    calc
      (∑ i : ZMod 5, min (d i) (d (i + 1)))
          = ∑ i : ZMod 5, min (d (i + sh)) (d (i + 1 + sh)) := by
            refine (Fintype.sum_equiv (Equiv.addRight sh) _ _ fun i => ?_).symm
            change min (d (i + sh)) (d (i + 1 + sh)) = min (d (i + sh)) (d (i + sh + 1))
            rw [show i + sh + 1 = i + 1 + sh by ring]
      _ = ∑ i : ZMod 5, (min (d' i) (d' (i + 1)) + t) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hd_eq i, hd_eq (i + 1)]
            omega
      _ = (∑ i : ZMod 5, min (d' i) (d' (i + 1))) + 5 * t := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have h04 : ∑ j : ZMod 5, min (d' j + d' (j + 1) + d' (j + 3)) (d' (j + 2) + d' (j + 4)) ≤
      (∑ i : ZMod 5, d' i) + 2 * ∑ i : ZMod 5, min (d' i) (d' (i + 1)) := by
    rw [zmod5_sum, zmod5_sum, zmod5_sum]
    have hz0 : (0 : ZMod 5) + 1 = 1 := by decide
    have hz03 : (0 : ZMod 5) + 3 = 3 := by decide
    have hz02 : (0 : ZMod 5) + 2 = 2 := by decide
    have hz04 : (0 : ZMod 5) + 4 = 4 := by decide
    have hz1 : (1 : ZMod 5) + 1 = 2 := by decide
    have hz2 : (1 : ZMod 5) + 3 = 4 := by decide
    have hz3 : (1 : ZMod 5) + 2 = 3 := by decide
    have hz4 : (1 : ZMod 5) + 4 = 0 := by decide
    have hz5 : (2 : ZMod 5) + 1 = 3 := by decide
    have hz6 : (2 : ZMod 5) + 3 = 0 := by decide
    have hz7 : (2 : ZMod 5) + 2 = 4 := by decide
    have hz8 : (2 : ZMod 5) + 4 = 1 := by decide
    have hz9 : (3 : ZMod 5) + 1 = 4 := by decide
    have hz10 : (3 : ZMod 5) + 3 = 1 := by decide
    have hz11 : (3 : ZMod 5) + 2 = 0 := by decide
    have hz12 : (3 : ZMod 5) + 4 = 2 := by decide
    have hz13 : (4 : ZMod 5) + 1 = 0 := by decide
    have hz14 : (4 : ZMod 5) + 3 = 2 := by decide
    have hz15 : (4 : ZMod 5) + 2 = 1 := by decide
    have hz16 : (4 : ZMod 5) + 4 = 3 := by decide
    simp only [hz0, hz03, hz02, hz04, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11,
      hz12, hz13, hz14, hz15, hz16, hd'4, add_zero, zero_add]
    have hbase := five_cut_deg_bound_zero4 (d' 0) (d' 1) (d' 2) (d' 3)
    omega
  omega

end Stage2Algebra

section Stage2Peel

variable {W : Type*} [Fintype W] [DecidableEq W]

private lemma late_peel_rho_poly {S0 S k r : ℤ}
    (hk5000 : 5000 ≤ k) (hr0 : 0 ≤ r) (hr399 : r ≤ 399)
    (hS0 : S0 = 400 * k + r) (hS : S = 399 * k + r) :
    40 * 4001 * S ^ 2 ≤ 4 * 39998 * S0 ^ 2 - 150000 * (2 * k * S0 - k * (k - 1)) := by
  subst hS0; subst hS
  nlinarith

private lemma late_peel_t_poly {S0 S k r : ℤ}
    (hk5000 : 5000 ≤ k) (hr0 : 0 ≤ r) (hr399 : r ≤ 399)
    (hS0 : S0 = 400 * k + r) (hS : S = 399 * k + r) :
    794 * S ^ 2 ≤ 800 * S0 ^ 2 - 1875 * (2 * k * S0 - k * (k - 1)) := by
  subst hS0; subst hS
  nlinarith

private lemma late_peel_step_eloss {E d R S0 : ℕ}
    (hRS : R + 1 ≤ S0)
    (hE : 16 * E ≤ 3 * (2 * R * S0 - R * (R - 1)))
    (hd : 8 * d ≤ 3 * (S0 - R)) :
    16 * (E + d) ≤ 3 * (2 * (R + 1) * S0 - (R + 1) * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp only [Nat.zero_mul, Nat.mul_zero, Nat.sub_zero, Nat.zero_add] at hE hd ⊢
    omega
  · have hk1 : R * (R - 1) ≤ 2 * R * S0 :=
      calc R * (R - 1) ≤ R * R := Nat.mul_le_mul_left R (Nat.sub_le R 1)
        _ ≤ R * S0 := Nat.mul_le_mul_left R (by omega)
        _ ≤ (2 * R) * S0 := Nat.mul_le_mul_right S0 (by omega)
    have hk2 : (R + 1) * R ≤ 2 * (R + 1) * S0 :=
      calc (R + 1) * R ≤ (R + 1) * (2 * S0) := Nat.mul_le_mul_left (R + 1) (by omega)
        _ = 2 * (R + 1) * S0 := by ring
    zify [hk1, hk2, show R ≤ S0 by omega, hRpos] at hRS hE hd ⊢
    nlinarith

private lemma late_peel_wayA {del0 delS E_loss S S0 k d_prod : ℕ}
    (hdel_loss : 2 * del0 ≤ 2 * delS + E_loss)
    (hminj : delS ≤ d_prod)
    (hj : 25 * d_prod ≤ S ^ 2 - 3 * k * S)
    (hE_loss : 16 * E_loss ≤ 3 * (2 * k * S0 - k * (k - 1)))
    (hS_eq : S + k = S0) (h400k : 400 * k < S0) (hk_pos : 1 ≤ k) :
    25 * del0 ≤ S0 ^ 2 := by
  have hk1 : k * (k - 1) ≤ 2 * k * S0 :=
    calc k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      _ ≤ k * S0 := Nat.mul_le_mul_left k (by omega)
      _ ≤ (2 * k) * S0 := Nat.mul_le_mul_right S0 (by omega)
  have h3k : 3 * k * S ≤ S ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right S (by omega)
  have hk1z : (1 : ℤ) ≤ k := by exact_mod_cast hk_pos
  zify [h3k, hk1, show k ≤ S0 by omega, show 1 ≤ k from hk_pos] at hdel_loss hminj hj hE_loss hS_eq h400k ⊢
  nlinarith [sq_nonneg ((k : ℤ) - 1),
    mul_nonneg (show (0 : ℤ) ≤ k by omega) (show (0 : ℤ) ≤ S0 - 400 * k - 1 by omega)]

private lemma late_peel_sum_prod_ub {a : ZMod 5 → ℕ} {S_card k S0_card : ℕ}
    (ha_sum : ∑ i : ZMod 5, a i = S_card)
    (hwayA : ∀ i : ZMod 5, S_card ^ 2 - 3 * k * S_card < 25 * (a i * a (i + 1)))
    (hS_eq : S_card + k = S0_card) (h400k : 400 * k < S0_card) (hk_pos : 1 ≤ k) :
    5 * (∑ j : ZMod 5, a j * a (j + 1)) ≤ S_card ^ 2 + 2 * k ^ 2 := by
  have hS_pos : 0 < S_card := by omega
  let x : ZMod 5 → ℚ := fun i => (a i : ℚ) / (S_card : ℚ)
  let c : ℚ := (3 * (k : ℚ)) / (25 * (S_card : ℚ))
  have hScard_pos : (0 : ℚ) < (S_card : ℚ) := by positivity
  have hx_nn : ∀ i, 0 ≤ x i := fun i => by positivity
  have hx_sum : ∑ i : ZMod 5, x i = 1 := by
    have h1 : ∑ i : ZMod 5, x i = (∑ i : ZMod 5, (a i : ℚ)) / (S_card : ℚ) := by
      simp only [x, div_eq_mul_inv, ← Finset.sum_mul]
    rw [h1, ← Nat.cast_sum, ha_sum, div_self hScard_pos.ne']
  have hc0 : 0 ≤ c := by positivity
  have hc_ub : c ≤ 3 / 1000 := by
    dsimp [c]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (400 * k : ℚ) < S0_card := by exact_mod_cast h400k
    have : (S_card : ℚ) + k = S0_card := by exact_mod_cast hS_eq
    nlinarith
  have hmin_x : ∀ i : ZMod 5, 1 / 25 - c ≤ x i * x (i + 1) := by
    intro i
    have hi_nat := hwayA i
    have hi_q : ((S_card : ℚ) ^ 2 - 3 * (k : ℚ) * S_card) <
        25 * ((a i : ℚ) * a (i + 1)) := by
      have h3k : 3 * k * S_card ≤ S_card ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right S_card (by omega)
      zify [h3k] at hi_nat
      exact_mod_cast hi_nat
    dsimp [x, c]
    rw [div_mul_div_comm]
    calc
      1 / 25 - 3 * (k : ℚ) / (25 * S_card)
          = ((S_card : ℚ) ^ 2 - 3 * (k : ℚ) * S_card) / (25 * (S_card : ℚ) ^ 2) := by
            field_simp
      _ ≤ (25 * ((a i : ℚ) * a (i + 1))) / (25 * (S_card : ℚ) ^ 2) := by
            gcongr
      _ = (a i : ℚ) * a (i + 1) / ((S_card : ℚ) * S_card) := by
            field_simp
  have hq_ub := sum_pair_le_of_min_pair_ge x hx_nn hx_sum c hc0 hc_ub hmin_x
  have hq_sum : ∑ i : ZMod 5, x i * x (i + 1) =
      (∑ i : ZMod 5, ((a i : ℚ) * a (i + 1))) / (S_card : ℚ) ^ 2 := by
    simp only [x, div_mul_div_comm, ← sq, ← Finset.sum_div]
  rw [hq_sum] at hq_ub
  have hmul_q : (∑ i : ZMod 5, ((a i : ℚ) * a (i + 1))) ≤
      (1 / 5) * (S_card : ℚ) ^ 2 + ((51 / 10) * c) ^ 2 * (S_card : ℚ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hq_ub (sq_nonneg (S_card : ℚ))
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hScard_pos.ne')] at h1
    linarith
  have hc_sq : ((51 / 10) * c) ^ 2 * (S_card : ℚ) ^ 2 ≤ (2 / 5) * (k : ℚ) ^ 2 := by
    dsimp [c]
    have : ((51 / 10 : ℚ) * (3 * (k : ℚ) / (25 * (S_card : ℚ)))) ^ 2 * (S_card : ℚ) ^ 2 =
        (23409 / 62500 : ℚ) * (k : ℚ) ^ 2 := by
      field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have h5q : (5 : ℚ) * ∑ i : ZMod 5, ((a i : ℚ) * a (i + 1)) ≤
      (S_card : ℚ) ^ 2 + 2 * (k : ℚ) ^ 2 := by linarith
  exact_mod_cast h5q

private lemma late_peel_wayB_contra {del0 edgesR sum_prod sum_deg S_card k S0_card : ℕ}
    (hsum5_cut : 5 * del0 ≤ sum_prod + sum_deg + 5 * k ^ 2 + 5 * edgesR)
    (hsum_prod_ub : 5 * sum_prod ≤ S_card ^ 2 + 2 * k ^ 2)
    (hman_R : 4 * edgesR ≤ k ^ 2)
    (hdeg_R_sum : 8 * sum_deg ≤ 3 * k * S0_card)
    (hS_eq : S_card + k = S0_card) (h400k : 400 * k < S0_card) (hk_pos : 1 ≤ k) :
    25 * del0 ≤ S0_card ^ 2 := by
  have h200 : 200 * del0 ≤ 8 * S_card ^ 2 + 16 * k ^ 2 + 15 * k * S0_card + 250 * k ^ 2 := by
    linarith
  zify [show k ≤ S0_card by omega] at hS_eq h200 h400k hk_pos ⊢
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ k by omega) (show (0 : ℤ) ≤ S0_card - 400 * k - 1 by omega)]

theorem stage2_high_density_peel_ge (H : SimpleGraph W) [DecidableRel H.Adj] (hcf : H.CliqueFree 3)
    {L : ℕ} (hL : 2000000 ≤ L) (S₀ : Finset W) (hS₀_card : L ≤ S₀.card)
    (hexcess : S₀.card ^ 2 < 25 * minBipDelOn H S₀)
    (hdense : 39998 * S₀.card ^ 2 ≤ 100000 * (2 * (edgesOn H S₀).card)) :
    ∃ S_late : Finset W, S_late ⊆ S₀ ∧ 399 * L ≤ 400 * S_late.card ∧
      4001 * S_late.card ^ 2 ≤ 10000 * (2 * (edgesOn H S_late).card) ∧
      794 * S_late.card ^ 2 ≤ 10000 * (2 * minBipDelOn H S_late) := by
  classical
  let k_max := S₀.card / 400
  have hk_max_le : 400 * k_max ≤ S₀.card := Nat.mul_div_le S₀.card 400
  have hk_max_ge : S₀.card < 400 * k_max + 400 := by
    have := Nat.div_add_mod S₀.card 400
    have hmod := Nat.mod_lt S₀.card (by decide : 0 < 400)
    omega
  have hk_max_pos : 5000 ≤ k_max := by omega
  have aux : ∀ rem : ℕ, ∀ S R : Finset W, ∀ E_loss : ℕ,
      rem = k_max - R.card →
      Disjoint S R → S ∪ R = S₀ → R.card ≤ k_max →
      2 * minBipDelOn H S₀ ≤ 2 * minBipDelOn H S + E_loss →
      (edgesOn H S₀).card ≤ (edgesOn H S).card + E_loss →
      (∀ w ∈ R, 8 * degOn H S w ≤ 3 * S₀.card) →
      16 * E_loss ≤ 3 * (2 * R.card * S₀.card - R.card * (R.card - 1)) →
      ∃ S_late : Finset W, S_late ⊆ S₀ ∧ 399 * L ≤ 400 * S_late.card ∧
        4001 * S_late.card ^ 2 ≤ 10000 * (2 * (edgesOn H S_late).card) ∧
        794 * S_late.card ^ 2 ≤ 10000 * (2 * minBipDelOn H S_late) := by
    intro rem
    induction rem with
    | zero =>
      intro S R E_loss hrem hdisj hunion hR_le hdel_loss hedge_loss _ hE_loss
      have hR_eq : R.card = k_max := by omega
      have hS_sub : S ⊆ S₀ := by rw [← hunion]; exact Finset.subset_union_left
      have hcard_sum : S.card + R.card = S₀.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hS_eq : S.card + k_max = S₀.card := by omega
      have hS_ge : 399 * L ≤ 400 * S.card := by omega
      have h16E : 16 * E_loss ≤ 3 * (2 * k_max * S₀.card - k_max * (k_max - 1)) := by
        simpa [hR_eq] using hE_loss
      have hk1 : k_max * (k_max - 1) ≤ 2 * k_max * S₀.card := by
        calc k_max * (k_max - 1) ≤ k_max * k_max := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ ≤ 2 * k_max * S₀.card := by nlinarith [hk_max_le]
      let r : ℤ := (S₀.card : ℤ) - 400 * (k_max : ℤ)
      have hr0 : 0 ≤ r := by dsimp [r]; zify at hk_max_le ⊢; omega
      have hr399 : r ≤ 399 := by dsimp [r]; zify at hk_max_ge ⊢; omega
      have hk5000 : (5000 : ℤ) ≤ k_max := by zify at hk_max_pos; omega
      have hS0z : (S₀.card : ℤ) = 400 * (k_max : ℤ) + r := by dsimp [r]; ring
      have hSz : (S.card : ℤ) = 399 * (k_max : ℤ) + r := by
        dsimp [r]; zify at hS_eq; omega
      have hrho_late : 4001 * S.card ^ 2 ≤ 10000 * (2 * (edgesOn H S).card) := by
        have h_mul : 40 * (10000 * (2 * ((edgesOn H S).card : ℤ))) ≥
            4 * 39998 * (S₀.card : ℤ) ^ 2 -
              150000 * (2 * (k_max : ℤ) * S₀.card - k_max * (k_max - 1)) := by
          zify [hk1, show 1 ≤ k_max by omega] at hedge_loss hdense h16E ⊢
          linarith [hedge_loss, hdense, h16E]
        have h_poly := late_peel_rho_poly hk5000 hr0 hr399 hS0z hSz
        zify
        linarith [h_mul, h_poly]
      have ht_late : 794 * S.card ^ 2 ≤ 10000 * (2 * minBipDelOn H S) := by
        have h_mul : (10000 : ℤ) * (2 * (minBipDelOn H S : ℤ)) ≥
            800 * (S₀.card : ℤ) ^ 2 -
              1875 * (2 * (k_max : ℤ) * S₀.card - k_max * (k_max - 1)) := by
          zify [hk1, show 1 ≤ k_max by omega] at hdel_loss hexcess h16E ⊢
          linarith [hdel_loss, hexcess, h16E]
        have h_poly := late_peel_t_poly hk5000 hr0 hr399 hS0z hSz
        zify
        linarith [h_mul, h_poly]
      exact ⟨S, hS_sub, hS_ge, hrho_late, ht_late⟩
    | succ rem' ih =>
      intro S R E_loss hrem hdisj hunion hR_le hdel_loss hedge_loss hR_deg hE_loss
      have hR_lt : R.card < k_max := by omega
      have hcard_sum : S.card + R.card = S₀.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hS_pos : 0 < S.card := by omega
      by_cases hpeel : ∃ v ∈ S, 8 * degOn H S v ≤ 3 * S.card
      · obtain ⟨v, hv, hdegv⟩ := hpeel
        let S' := S.erase v
        let R' := insert v R
        let E_loss' := E_loss + degOn H S v
        have hvR : v ∉ R := Finset.disjoint_left.mp hdisj hv
        have hdisj' : Disjoint S' R' := by
          rw [Finset.disjoint_left]
          intro w hwS hwR
          rw [Finset.mem_erase] at hwS
          rw [Finset.mem_insert] at hwR
          rcases hwR with rfl | hwR
          · exact hwS.1 rfl
          · exact Finset.disjoint_left.mp hdisj hwS.2 hwR
        have hunion' : S' ∪ R' = S₀ := by
          rw [← hunion]
          ext w
          simp only [S', R', Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          by_cases hwv : w = v
          · subst hwv; simp [hv]
          · simp [hwv]
        have hR'card : R'.card = R.card + 1 := Finset.card_insert_of_notMem hvR
        have hR'_le : R'.card ≤ k_max := by omega
        have hrem' : rem' = k_max - R'.card := by omega
        have hdel_loss' : 2 * minBipDelOn H S₀ ≤ 2 * minBipDelOn H S' + E_loss' := by
          have hs := peel_step_minBipDelOn H S hv
          dsimp only [S', E_loss']
          omega
        have hedge_loss' : (edgesOn H S₀).card ≤ (edgesOn H S').card + E_loss' := by
          have hs := peel_step_edgesOn H S hv
          dsimp only [S', E_loss']
          omega
        have hR'_deg : ∀ w ∈ R', 8 * degOn H S' w ≤ 3 * S₀.card := by
          intro w hw
          have hsub : S' ⊆ S := Finset.erase_subset v S
          have hm : degOn H S' w ≤ degOn H S w := degOn_mono hsub w
          rw [Finset.mem_insert] at hw
          rcases hw with rfl | hwR
          · have hS_le : S.card ≤ S₀.card := by omega
            omega
          · exact (Nat.mul_le_mul_left 8 hm).trans (hR_deg w hwR)
        have hE_loss' : 16 * E_loss' ≤ 3 * (2 * R'.card * S₀.card - R'.card * (R'.card - 1)) := by
          rw [hR'card]
          dsimp only [E_loss']
          have hS_eq' : S.card = S₀.card - R.card := by omega
          exact late_peel_step_eloss (by omega) hE_loss (by rw [← hS_eq']; exact hdegv)
        exact ih S' R' E_loss' hrem' hdisj' hunion' hR'_le hdel_loss' hedge_loss' hR'_deg hE_loss'
      · exfalso
        push_neg at hpeel
        let k := R.card
        have hS_eq : S.card + k = S₀.card := hcard_sum
        have hS_sub : S ⊆ S₀ := by rw [← hunion]; exact Finset.subset_union_left
        have hR_sub : R ⊆ S₀ := by rw [← hunion]; exact Finset.subset_union_right
        have hdeg_ind : ∀ u : S, 3 * Fintype.card S < 8 * (letI := Classical.decRel (H.induce (S : Set W)).Adj;
            (H.induce (S : Set W)).degree u) := by
          rintro ⟨u, hu⟩
          rw [Fintype.card_coe, ← degOn_eq_induce_degree H S hu]
          exact hpeel u hu
        have hcf_ind : (H.induce (S : Set W)).CliqueFree 3 := cliqueFree_induce hcf S
        obtain ⟨f, hf⟩ := @haggkvist_c5_hom S _ _ (H.induce (S : Set W)) (Classical.decRel _) hcf_ind hdeg_ind
        let f₀ : W → ZMod 5 := fun w => if hw : w ∈ S then f ⟨w, hw⟩ else 0
        have hf₀ : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → f₀ u + 1 = f₀ v ∨ f₀ v + 1 = f₀ u := by
          intro u hu v hv huv
          simp only [f₀, dif_pos hu, dif_pos hv]
          exact hf ⟨u, hu⟩ ⟨v, hv⟩ huv
        let P : ZMod 5 → Finset W := fun i => S.filter (fun w => f₀ w = i)
        let a : ZMod 5 → ℕ := fun i => (P i).card
        have ha_sum : ∑ i : ZMod 5, a i = S.card := by
          have hpart : S = Finset.univ.biUnion P := by
            ext w
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, Finset.mem_filter]
            exact ⟨fun hw => ⟨f₀ w, hw, rfl⟩, fun ⟨_, hw, _⟩ => hw⟩
          have hdisjP : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 5)) P := by
            intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro w hwi hwj
            simp only [P, Finset.mem_filter] at hwi hwj
            exact hij (hwi.2.symm.trans hwj.2)
          conv_rhs => rw [hpart]
          rw [Finset.card_biUnion (fun i _ j _ hij => hdisjP (Finset.mem_univ i) (Finset.mem_univ j) hij)]
        have hcut_del_le : ∀ j : ZMod 5, minBipDelOn H S ≤ a j * a (j + 1) := by
          intro j
          obtain ⟨Hbip, hle, hbip, hdel1, hdel2⟩ := exists_bipartite_del_c5_part (H.induce (S : Set W)) f hf j
          have hmin := minBipDelOn_le_induce_del H S hle hbip
          have hpart_card : ∀ (i : ZMod 5) (ft : Fintype (S : Set W))
              (dp : DecidablePred (fun v : (S : Set W) => f v = i)),
              (@Finset.filter (S : Set W) (fun v : (S : Set W) => f v = i) dp (@Finset.univ _ ft)).card = a i := by
            intro i ft dp
            refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              have huS : u.1 ∈ S := u.2
              simp only [P, Finset.mem_filter, f₀, dif_pos huS]
              exact ⟨huS, hu⟩
            · intro u₁ _ u₂ _ h; exact Subtype.ext h
            · intro w hw
              simp only [P, Finset.mem_filter, f₀] at hw
              obtain ⟨hwS, hfw⟩ := hw
              rw [dif_pos hwS] at hfw
              exact ⟨⟨w, hwS⟩, by simp [hfw], rfl⟩
          have heqL : (letI := Classical.decRel (H.induce (S : Set W)).Adj;
              letI := Classical.decRel Hbip.Adj;
              ((H.induce (S : Set W)).edgeFinset \ Hbip.edgeFinset).card) =
              ((H.induce (S : Set W)).edgeFinset \
                (letI := Classical.decRel Hbip.Adj; Hbip.edgeFinset)).card := by
            refine congrArg Finset.card (congrArg₂ (· \ ·) ?_ rfl)
            ext e
            simp only [SimpleGraph.mem_edgeFinset]
          have hdel12 := hdel1.trans hdel2
          dsimp only at hdel12
          rw [hpart_card j _ _, hpart_card (j + 1) _ _] at hdel12
          exact hmin.trans (heqL ▸ hdel12)
        by_cases hk0 : k = 0
        · have hR_empty : R = ∅ := Finset.card_eq_zero.mp hk0
          have hS_eq0 : S = S₀ := by simpa [hR_empty] using hunion
          obtain ⟨j, hj⟩ := am_gm_five_pair a
          rw [ha_sum, hS_eq0] at hj
          have hminj := hcut_del_le j
          rw [hS_eq0] at hminj
          have : 25 * minBipDelOn H S₀ ≤ 25 * (a j * a (j + 1)) := Nat.mul_le_mul_left 25 hminj
          omega
        have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        by_cases hwayA : ∃ j : ZMod 5, 25 * (a j * a (j + 1)) ≤ S.card ^ 2 - 3 * k * S.card
        · obtain ⟨j, hj⟩ := hwayA
          have hminj := hcut_del_le j
          have h25 := late_peel_wayA hdel_loss hminj hj hE_loss hS_eq (by omega) hk_pos
          omega
        · push_neg at hwayA
          -- Way B: all 5 pairs satisfy `S.card ^ 2 - 3 * k * S.card < 25 * (a j * a (j + 1))`
          have hsum_prod_ub : 5 * (∑ j : ZMod 5, a j * a (j + 1)) ≤ S.card ^ 2 + 2 * k ^ 2 :=
            late_peel_sum_prod_ub ha_sum hwayA hS_eq (by omega) hk_pos
          -- Now extend all 5 C₅-cuts to S₀ = S ∪ R!
          let d : W → ZMod 5 → ℕ := fun w i => ((P i).filter (H.Adj w)).card
          let miss : ZMod 5 → ℕ := fun i =>
            ((P i ×ˢ P (i + 1)).filter (fun p : W × W => ¬ H.Adj p.1 p.2)).card
          let cross : ZMod 5 → ℕ := fun i =>
            ((P i ×ˢ P (i + 1)).filter (fun p : W × W => H.Adj p.1 p.2)).card
          have hpair_split : ∀ i : ZMod 5, cross i + miss i = a i * a (i + 1) := by
            intro i
            dsimp [cross, miss, a]
            rw [← Finset.card_product]
            exact Finset.card_filter_add_card_filter_not (s := P i ×ˢ P (i + 1))
              (p := fun p => H.Adj p.1 p.2)
          have hmiss_prod : ∀ w ∈ R, ∀ i : ZMod 5, d w i * d w (i + 1) ≤ miss i := by
            intro w _ i
            dsimp [d, miss]
            rw [← Finset.card_product]
            refine Finset.card_le_card ?_
            intro p hp
            rw [Finset.mem_product] at hp
            have hp1 := Finset.mem_filter.mp hp.1
            have hp2 := Finset.mem_filter.mp hp.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1.1, hp2.1⟩, ?_⟩
            intro hadj
            exact hcf {w, p.1, p.2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hp1.2, hp2.2, hadj⟩)
          have hmin_sq : ∀ w ∈ R, ∀ i : ZMod 5, min (d w i) (d w (i + 1)) ^ 2 ≤ miss i := by
            intro w hw i
            have hm1 : min (d w i) (d w (i + 1)) ≤ d w i := min_le_left _ _
            have hm2 : min (d w i) (d w (i + 1)) ≤ d w (i + 1) := min_le_right _ _
            rw [sq]
            exact (Nat.mul_le_mul hm1 hm2).trans (hmiss_prod w hw i)
          have hsum_R_min : ∀ i : ZMod 5,
              2 * (∑ w ∈ R, min (d w i) (d w (i + 1))) ≤ miss i + k ^ 2 := by
            intro i
            have hpt : ∀ w ∈ R, 2 * k * min (d w i) (d w (i + 1)) ≤ miss i + k ^ 2 := by
              intro w hw
              have hsq := hmin_sq w hw i
              zify at hsq ⊢
              nlinarith [sq_nonneg ((min (d w i) (d w (i + 1)) : ℤ) - k)]
            have hsum_k : k * (2 * ∑ w ∈ R, min (d w i) (d w (i + 1))) ≤ k * (miss i + k ^ 2) := by
              calc
                k * (2 * ∑ w ∈ R, min (d w i) (d w (i + 1)))
                    = ∑ w ∈ R, 2 * k * min (d w i) (d w (i + 1)) := by
                      rw [Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun w _ => by ring
                _ ≤ ∑ _w ∈ R, (miss i + k ^ 2) := Finset.sum_le_sum fun w hw => hpt w hw
                _ = k * (miss i + k ^ 2) := by
                      rw [Finset.sum_const, smul_eq_mul]
            exact Nat.le_of_mul_le_mul_left hsum_k hk_pos
          have hsum_R_min_all :
              2 * (∑ w ∈ R, ∑ i : ZMod 5, min (d w i) (d w (i + 1))) ≤
                (∑ i : ZMod 5, miss i) + 5 * k ^ 2 := by
            rw [Finset.sum_comm, Finset.mul_sum]
            calc
              ∑ i : ZMod 5, 2 * ∑ w ∈ R, min (d w i) (d w (i + 1))
                  ≤ ∑ i : ZMod 5, (miss i + k ^ 2) := Finset.sum_le_sum fun i _ => hsum_R_min i
              _ = (∑ i : ZMod 5, miss i) + 5 * k ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
                    smul_eq_mul, mul_comm]
          have hsum_d_deg : ∀ w ∈ R, (∑ i : ZMod 5, d w i) = degOn H S w := by
            intro w _
            dsimp [d, degOn]
            have hpart_f : S.filter (H.Adj w) = Finset.univ.biUnion (fun i : ZMod 5 => (P i).filter (H.Adj w)) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, P]
              constructor
              · rintro ⟨hu, hwu⟩; exact ⟨f₀ u, ⟨hu, rfl⟩, hwu⟩
              · rintro ⟨_, ⟨hu, _⟩, hwu⟩; exact ⟨hu, hwu⟩
            have hdisj_f : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 5))
                (fun i : ZMod 5 => (P i).filter (H.Adj w)) := by
              intro i _ j _ hij
              rw [Function.onFun, Finset.disjoint_left]
              intro u hui huj
              simp only [P, Finset.mem_filter] at hui huj
              exact hij (hui.1.2.symm.trans huj.1.2)
            rw [hpart_f, Finset.card_biUnion (fun i _ j _ hij => hdisj_f (Finset.mem_univ i) (Finset.mem_univ j) hij)]
          have hcut_j : ∀ j : ZMod 5, minBipDelOn H S₀ ≤
              cross j + (∑ w ∈ R, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4))) +
                (edgesOn H R).card := by
            intro j
            let c_j : W → Bool := fun w =>
              if w ∈ S then decide (f₀ w = j ∨ f₀ w = j + 1 ∨ f₀ w = j + 3)
              else decide (d w j + d w (j + 1) + d w (j + 3) ≤ d w (j + 2) + d w (j + 4))
            refine (minBipDelOn_le H S₀ c_j).trans ?_
            let F_j := H.edgeFinset.filter (fun e => edgePredOn S₀ e = true ∧ edgeMonoPred' c_j e = true)
            let F_SS' := ((P j ×ˢ P (j + 1)).filter (fun p : W × W => H.Adj p.1 p.2)).image
              (fun p : W × W => s(p.1, p.2))
            let F_RS := ((R ×ˢ S).filter (fun p : W × W => H.Adj p.1 p.2 ∧ c_j p.1 = c_j p.2)).image
              (fun p : W × W => s(p.1, p.2))
            have hsub : F_j ⊆ F_SS' ∪ (F_RS ∪ edgesOn H R) := by
              intro e he
              rw [Finset.mem_filter] at he
              induction e using Sym2.ind with
              | _ x y =>
                rw [H.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
                simp only [edgePredOn, edgeMonoPred', Sym2.lift_mk, decide_eq_true_eq] at he
                obtain ⟨hxy, ⟨hx0, hy0⟩, hcxy⟩ := he
                rw [← hunion, Finset.mem_union] at hx0 hy0
                simp only [Finset.mem_union]
                rcases hx0 with hxS | hxR <;> rcases hy0 with hyS | hyR
                · left
                  have hadj := hf₀ x hxS y hyS hxy
                  obtain ⟨dx, hdx⟩ : ∃ dx : ZMod 5, dx = f₀ x - j := ⟨_, rfl⟩
                  obtain ⟨dy, hdy⟩ : ∃ dy : ZMod 5, dy = f₀ y - j := ⟨_, rfl⟩
                  have hstep : dx + 1 = dy ∨ dy + 1 = dx := by
                    rcases hadj with h | h
                    · left; rw [hdx]; calc f₀ x - j + 1 = f₀ x + 1 - j := by ring
                        _ = f₀ y - j := by rw [h]
                        _ = dy := hdy.symm
                    · right; rw [hdy]; calc f₀ y - j + 1 = f₀ y + 1 - j := by ring
                        _ = f₀ x - j := by rw [h]
                        _ = dx := hdx.symm
                  have hcx : c_j x = decide (dx = 0 ∨ dx = 1 ∨ dx = 3) := by
                    simp only [c_j, if_pos hxS]
                    rw [hdx, decide_eq_decide]
                    constructor <;> rintro (h | h | h)
                    · left; rw [h, sub_self]
                    · right; left; rw [h]; ring
                    · right; right; rw [h]; ring
                    · left; exact sub_eq_zero.mp h
                    · right; left; linear_combination h
                    · right; right; linear_combination h
                  have hcy : c_j y = decide (dy = 0 ∨ dy = 1 ∨ dy = 3) := by
                    simp only [c_j, if_pos hyS]
                    rw [hdy, decide_eq_decide]
                    constructor <;> rintro (h | h | h)
                    · left; rw [h, sub_self]
                    · right; left; rw [h]; ring
                    · right; right; rw [h]; ring
                    · left; exact sub_eq_zero.mp h
                    · right; left; linear_combination h
                    · right; right; linear_combination h
                  rw [hcx, hcy] at hcxy
                  have hpair_01 : (dx = 0 ∧ dy = 1) ∨ (dx = 1 ∧ dy = 0) := by
                    exact (by decide : ∀ a b : ZMod 5,
                      a + 1 = b ∨ b + 1 = a →
                      decide (a = 0 ∨ a = 1 ∨ a = 3) = decide (b = 0 ∨ b = 1 ∨ b = 3) →
                      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) dx dy hstep hcxy
                  rcases hpair_01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
                  · rw [hdx] at h0; rw [hdy] at h1
                    have hfxj : f₀ x = j := sub_eq_zero.mp h0
                    have hfyj : f₀ y = j + 1 := by linear_combination h1
                    refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxS, hfxj⟩,
                        Finset.mem_filter.mpr ⟨hyS, hfyj⟩⟩, hxy⟩, rfl⟩
                  · rw [hdx] at h1; rw [hdy] at h0
                    have hfyj : f₀ y = j := sub_eq_zero.mp h0
                    have hfxj : f₀ x = j + 1 := by linear_combination h1
                    refine Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hyS, hfyj⟩,
                        Finset.mem_filter.mpr ⟨hxS, hfxj⟩⟩, hxy.symm⟩, Sym2.eq_swap⟩
                · right; left
                  refine Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hyR, hxS⟩, hxy.symm, hcxy.symm⟩, Sym2.eq_swap⟩
                · right; left
                  refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hxR, hyS⟩, hxy, hcxy⟩, rfl⟩
                · right; right
                  simp only [edgesOn, Finset.mem_filter]
                  simp only [H.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgePredOn, Sym2.lift_mk,
                    decide_eq_true_eq]
                  exact ⟨hxy, hxR, hyR⟩
            have hcard_RS : F_RS.card ≤
                ∑ w ∈ R, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4)) := by
              calc
                F_RS.card ≤ ((R ×ˢ S).filter (fun p : W × W => H.Adj p.1 p.2 ∧ c_j p.1 = c_j p.2)).card :=
                  Finset.card_image_le
                _ = ∑ w ∈ R, (S.filter (fun u => H.Adj w u ∧ c_j w = c_j u)).card := by
                  rw [Finset.card_filter, Finset.sum_product]
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [Finset.card_filter]
                _ = ∑ w ∈ R, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4)) := by
                  refine Finset.sum_congr rfl fun w hw => ?_
                  have hwS : w ∉ S := fun h => Finset.disjoint_left.mp hdisj h hw
                  have hS_part : ∀ p : W → Prop, [DecidablePred p] →
                      (S.filter p).card = ∑ i : ZMod 5, ((P i).filter p).card := by
                    intro p _
                    have h1 : S.filter p = Finset.univ.biUnion (fun i : ZMod 5 => (P i).filter p) := by
                      ext u
                      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, P]
                      exact ⟨fun ⟨hu, hp⟩ => ⟨f₀ u, ⟨hu, rfl⟩, hp⟩, fun ⟨_, ⟨hu, _⟩, hp⟩ => ⟨hu, hp⟩⟩
                    have h2 : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 5))
                        (fun i : ZMod 5 => (P i).filter p) := by
                      intro i _ i' _ hii
                      rw [Function.onFun, Finset.disjoint_left]
                      intro u h1 h2
                      simp only [P, Finset.mem_filter] at h1 h2
                      exact hii (h1.1.2.symm.trans h2.1.2)
                    rw [h1, Finset.card_biUnion (fun i _ i' _ hii => h2 (Finset.mem_univ i) (Finset.mem_univ i') hii)]
                  have hcw : c_j w = decide (d w j + d w (j + 1) + d w (j + 3) ≤ d w (j + 2) + d w (j + 4)) := by
                    simp [c_j, hwS]
                  have hsub_i : ∀ i : ZMod 5, ∀ b : Bool,
                      ((P i).filter (fun u => H.Adj w u ∧ b = c_j u)).card =
                        if b = decide (i = j ∨ i = j + 1 ∨ i = j + 3) then d w i else 0 := by
                    intro i b
                    have hcongr : (P i).filter (fun u => H.Adj w u ∧ b = c_j u) =
                        (P i).filter (fun u => H.Adj w u ∧ b = decide (i = j ∨ i = j + 1 ∨ i = j + 3)) := by
                      ext u
                      simp only [Finset.mem_filter]
                      constructor
                      · rintro ⟨huP, hwu, hb⟩
                        have huS : u ∈ S := (Finset.mem_filter.mp huP).1
                        have hfu : f₀ u = i := (Finset.mem_filter.mp huP).2
                        refine ⟨huP, hwu, ?_⟩
                        simpa [c_j, huS, hfu] using hb
                      · rintro ⟨huP, hwu, hb⟩
                        have huS : u ∈ S := (Finset.mem_filter.mp huP).1
                        have hfu : f₀ u = i := (Finset.mem_filter.mp huP).2
                        refine ⟨huP, hwu, ?_⟩
                        simpa [c_j, huS, hfu] using hb
                    rw [hcongr]
                    by_cases hcond : b = decide (i = j ∨ i = j + 1 ∨ i = j + 3)
                    · simp [hcond, d]
                    · simp only [if_neg hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      exact fun _ _ h => hcond h.2
                  rw [hS_part (fun u => H.Adj w u ∧ c_j w = c_j u)]
                  simp_rw [hsub_i _ (c_j w)]
                  have hsum_sh : (∑ i : ZMod 5,
                      (if c_j w = decide (i = j ∨ i = j + 1 ∨ i = j + 3) then d w i else 0)) =
                      ∑ t : ZMod 5, (if c_j w = decide (j + t = j ∨ j + t = j + 1 ∨ j + t = j + 3)
                        then d w (j + t) else 0) :=
                    (Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun _ => rfl)).symm
                  have hsum_z5 : (∑ i : ZMod 5,
                      (if c_j w = decide (i = j ∨ i = j + 1 ∨ i = j + 3) then d w i else 0)) =
                      (if c_j w = true then d w j + d w (j + 1) + d w (j + 3) else d w (j + 2) + d w (j + 4)) := by
                    rw [hsum_sh, zmod5_sum]
                    have ht0 : j + (0 : ZMod 5) = j := add_zero j
                    have hn20 : j + 2 ≠ j := fun h => absurd (show (2 : ZMod 5) = 0 by linear_combination h) (by decide)
                    have hn21 : j + 2 ≠ j + 1 := fun h => absurd (show (1 : ZMod 5) = 0 by linear_combination h) (by decide)
                    have hn23 : j + 2 ≠ j + 3 := fun h => absurd (show (1 : ZMod 5) = 0 by linear_combination -h) (by decide)
                    have hn40 : j + 4 ≠ j := fun h => absurd (show (4 : ZMod 5) = 0 by linear_combination h) (by decide)
                    have hn41 : j + 4 ≠ j + 1 := fun h => absurd (show (3 : ZMod 5) = 0 by linear_combination h) (by decide)
                    have hn43 : j + 4 ≠ j + 3 := fun h => absurd (show (1 : ZMod 5) = 0 by linear_combination h) (by decide)
                    cases hcw' : c_j w <;> simp [ht0, hn20, hn21, hn23, hn40, hn41, hn43] <;> ring
                  rw [hsum_z5, hcw]
                  by_cases hle : d w j + d w (j + 1) + d w (j + 3) ≤ d w (j + 2) + d w (j + 4)
                  · simp [hle, min_eq_left hle]
                  · have hgt := le_of_not_ge hle
                    simp [hle, min_eq_right hgt]
            have hcard_SS : F_SS'.card ≤ cross j := Finset.card_image_le
            calc
              F_j.card ≤ (F_SS' ∪ (F_RS ∪ edgesOn H R)).card := Finset.card_le_card hsub
              _ ≤ F_SS'.card + (F_RS ∪ edgesOn H R).card := Finset.card_union_le _ _
              _ ≤ F_SS'.card + (F_RS.card + (edgesOn H R).card) :=
                  Nat.add_le_add_left (Finset.card_union_le _ _) _
              _ ≤ cross j + (∑ w ∈ R, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4))) +
                  (edgesOn H R).card := by omega
          have hsum5_cut : 5 * minBipDelOn H S₀ ≤
              (∑ j : ZMod 5, a j * a (j + 1)) + (∑ w ∈ R, degOn H S w) + 5 * k ^ 2 +
                5 * (edgesOn H R).card := by
            have h1 : 5 * minBipDelOn H S₀ ≤
                (∑ j : ZMod 5, cross j) +
                (∑ w ∈ R, ∑ j : ZMod 5, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4))) +
                5 * (edgesOn H R).card := by
              calc
                5 * minBipDelOn H S₀ = ∑ _j : ZMod 5, minBipDelOn H S₀ := by
                  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
                _ ≤ ∑ j : ZMod 5, (cross j +
                    (∑ w ∈ R, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4))) +
                    (edgesOn H R).card) := Finset.sum_le_sum fun j _ => hcut_j j
                _ = (∑ j : ZMod 5, cross j) +
                    (∑ w ∈ R, ∑ j : ZMod 5, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4))) +
                    5 * (edgesOn H R).card := by
                    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
                      smul_eq_mul]
                    rw [Finset.sum_comm]
            have h2 : (∑ w ∈ R, ∑ j : ZMod 5, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4))) ≤
                (∑ w ∈ R, degOn H S w) + 2 * (∑ w ∈ R, ∑ i : ZMod 5, min (d w i) (d w (i + 1))) := by
              calc
                (∑ w ∈ R, ∑ j : ZMod 5, min (d w j + d w (j + 1) + d w (j + 3)) (d w (j + 2) + d w (j + 4)))
                    ≤ ∑ w ∈ R, ((∑ i : ZMod 5, d w i) + 2 * ∑ i : ZMod 5, min (d w i) (d w (i + 1))) :=
                      Finset.sum_le_sum fun w _ => five_cut_deg_bound (d w)
                _ = (∑ w ∈ R, degOn H S w) + 2 * (∑ w ∈ R, ∑ i : ZMod 5, min (d w i) (d w (i + 1))) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                    congr 1
                    exact Finset.sum_congr rfl hsum_d_deg
            have h3 : (∑ j : ZMod 5, cross j) + (∑ i : ZMod 5, miss i) = ∑ j : ZMod 5, a j * a (j + 1) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => hpair_split j
            omega
          have hman_R : 4 * (edgesOn H R).card ≤ k ^ 2 := mantel_edgesOn_le H hcf R
          have hdeg_R_sum : 8 * (∑ w ∈ R, degOn H S w) ≤ 3 * k * S₀.card := by
            calc
              8 * ∑ w ∈ R, degOn H S w = ∑ w ∈ R, 8 * degOn H S w := by rw [Finset.mul_sum]
              _ ≤ ∑ _w ∈ R, 3 * S₀.card := Finset.sum_le_sum fun w hw => hR_deg w hw
              _ = 3 * k * S₀.card := by rw [Finset.sum_const, smul_eq_mul]; ring
          have h25 := late_peel_wayB_contra hsum5_cut hsum_prod_ub hman_R hdeg_R_sum hS_eq (by omega) hk_pos
          omega
  exact aux k_max S₀ ∅ 0 (by simp) (Finset.disjoint_empty_right S₀) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)

theorem stage2_high_density_peel (H : SimpleGraph W) [DecidableRel H.Adj] (hcf : H.CliqueFree 3)
    (S₀ : Finset W) (hS₀_card : 2000000 ≤ S₀.card)
    (hexcess : S₀.card ^ 2 < 25 * minBipDelOn H S₀)
    (hdense : 39998 * S₀.card ^ 2 ≤ 100000 * (2 * (edgesOn H S₀).card)) :
    ∃ S_late : Finset W, S_late ⊆ S₀ ∧ 1995000 ≤ S_late.card ∧
      4001 * S_late.card ^ 2 ≤ 10000 * (2 * (edgesOn H S_late).card) ∧
      794 * S_late.card ^ 2 ≤ 10000 * (2 * minBipDelOn H S_late) := by
  obtain ⟨S_late, hsub, hcard, hrho, ht⟩ :=
    stage2_high_density_peel_ge H hcf le_rfl S₀ hS₀_card hexcess hdense
  exact ⟨S_late, hsub, by omega, hrho, ht⟩

end Stage2Peel

end Erdos23



