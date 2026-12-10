import FormalConjecturesUtil

/-! # Triangle-removal selection of heavy two-anchor charts

If a linear family of triples lies in a graph, all but epsilon n² of them
contain a pair with Omega_epsilon(n) common neighbors in that same graph. -/

namespace Erdos104.HeavyTriangles
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def thirds (G : SimpleGraph V) (p r : V) : Finset V := by
  classical exact univ.filter (fun s ↦ G.Adj p r ∧ G.Adj p s ∧ G.Adj r s)

@[simp] lemma mem_thirds {G : SimpleGraph V} {p r s : V} :
    s ∈ thirds G p r ↔ G.Adj p r ∧ G.Adj p s ∧ G.Adj r s := by
  classical simp [thirds]

private lemma clique_count (G : SimpleGraph V) [DecidableRel G.Adj] {A : ℕ}
    (ha : ∀ p r,(thirds G p r).card ≤ A) : (G.cliqueFinset 3).card ≤ Fintype.card V ^ 2 * A := by
  classical
  let B (x : V × V) := (thirds G x.1 x.2).image (fun c ↦ ({x.1,x.2,c} : Finset V))
  have hsub : G.cliqueFinset 3 ⊆ univ.biUnion B := by
    intro t ht
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_image.mpr ⟨c,mem_thirds.mpr ⟨hab,hac,hbc⟩,rfl⟩⟩
  have m := card_biUnion_le_card_mul univ B A (fun x _ ↦ card_image_le.trans (ha x.1 x.2))
  simpa [Fintype.card_prod, sq] using (card_le_card hsub).trans m

def shadow (T : Finset (Finset V)) : SimpleGraph V where
  Adj p r := p ≠ r ∧ ∃ t ∈ T,p ∈ t ∧ r ∈ t
  symm := ⟨fun p r ⟨hne,t,ht,hp,hr⟩ ↦ ⟨hne.symm,t,ht,hr,hp⟩⟩
  loopless := ⟨fun v h ↦ h.1 rfl⟩

lemma shadow_mono {T L : Finset (Finset V)} (h : T ⊆ L) : shadow T ≤ shadow L := by
  rintro a b ⟨hab,t,ht,ha,hb⟩; exact ⟨hab,t,h ht,ha,hb⟩

lemma rich_pair_on_dense (T : Finset (Finset V)) (G : SimpleGraph V) {ε : ℝ} (he : 0<ε)
    (hsub : shadow T ≤ G) (hc : ∀ t∈T,t.card=3)
    (hd : (T : Set (Finset V)).Pairwise fun x y ↦ ((x : Set V) ∩ y).Subsingleton)
    {A : ℕ} (hA : 1/(A:ℝ) < triangleRemovalBound ε) (hAp : 0<A) (hn : 0<Fintype.card V)
    (hbig : ε * (Fintype.card V:ℝ)^2 ≤ T.card) :
    ∃ t∈T,∃ p∈t,∃ r∈t,p ≠ r ∧ Fintype.card V ≤ A*(thirds G p r).card := by
  classical
  let F := shadow T
  have hs : T ⊆ F.cliqueFinset 3 := by
    intro t ht
    refine mem_cliqueFinset_iff.mpr ⟨?_,hc t ht⟩
    intro a ha b hb hab
    exact ⟨hab,t,ht,ha,hb⟩
  have hh := farFromTriangleFree_of_disjoint_triangles (G:=F) T hs hd (ε:=ε) (by exact_mod_cast hbig)
  have hcount := hh.le_card_cliqueFinset
  by_contra! h
  have hsmall (p r : V) : (thirds F p r).card ≤ Fintype.card V / A := by
    by_cases hr : F.Adj p r
    · obtain ⟨hpr,t,ht,hp,hr⟩ := hr
      have hs' : thirds F p r ⊆ thirds G p r := by
        intro z hz; obtain ⟨h1,h2,h3⟩ := mem_thirds.mp hz
        exact mem_thirds.mpr ⟨hsub h1,hsub h2,hsub h3⟩
      apply (Nat.le_div_iff_mul_le hAp).mpr
      simpa [Nat.mul_comm] using (Nat.mul_le_mul_left A (card_le_card hs')).trans (h _ ht _ hp _ hr hpr).le
    · have hz : thirds F p r = ∅ := eq_empty_iff_forall_notMem.mpr
          (fun z he ↦ hr (mem_thirds.mp he).1)
      simp [hz]
  have hc := clique_count F hsmall
  have nd : A * (Fintype.card V / A) ≤ Fintype.card V := by simpa [Nat.mul_comm] using Nat.div_mul_le_self (Fintype.card V) A
  have nd' : ((Fintype.card V/A:ℕ):ℝ) ≤ (Fintype.card V:ℝ)/A := by
    apply (le_div_iff₀ (by exact_mod_cast hAp : (0:ℝ)<A)).mpr
    exact_mod_cast (mul_comm A _ ▸ nd : _*A ≤ _)
  have hnn : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  have ha : triangleRemovalBound ε * (Fintype.card V:ℝ)^3 ≤
        (Fintype.card V:ℝ)^2*((Fintype.card V/A:ℕ):ℝ) := hcount.trans (by exact_mod_cast hc)
  have hb := mul_le_mul_of_nonneg_left nd' (sq_nonneg (Fintype.card V:ℝ))
  have hx := mul_lt_mul_of_pos_right hA (pow_pos hnn 3)
  apply hx.not_ge
  calc
    triangleRemovalBound ε * (Fintype.card V:ℝ)^3 ≤ _ := ha.trans hb
    _ = (1/(A:ℝ)) * (Fintype.card V:ℝ)^3 := by ring

lemma few_without_rich_pair (ε : ℝ) (he : 0<ε) : ∃ A : ℕ, A>0 ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V], 0 < Fintype.card V →
      ∀ (T : Finset (Finset V)) (G : SimpleGraph V), shadow T ≤ G →
      (∀ t∈T,t.card=3) → ((T : Set (Finset V)).Pairwise fun x y ↦ ((x : Set V) ∩ y).Subsingleton) →
      ∃ L ⊆ T, ((T\L).card:ℝ) ≤ ε*(Fintype.card V:ℝ)^2 ∧
      ∀ t∈L, ∃ p∈t,∃ r∈t, p ≠ r ∧ Fintype.card V ≤ A*(thirds G p r).card := by
  classical
  obtain ⟨A,ha⟩ := exists_nat_gt ((triangleRemovalBound ε)⁻¹)
  have hpos := triangleRemovalBound_pos he
  have hA : 0<(A:ℝ) := lt_trans (inv_pos.mpr hpos) ha
  have hi : 1/(A:ℝ) < triangleRemovalBound ε := by
    simpa only [one_div, inv_inv] using inv_strictAnti₀ (inv_pos.mpr hpos) ha
  refine ⟨A,by exact_mod_cast hA,?_⟩
  intro V _ _ hn T G hg hc hd
  let L := T.filter fun t ↦ ∃ p∈t,∃ r∈t, p ≠ r ∧ Fintype.card V ≤ A*(thirds G p r).card
  refine ⟨L,filter_subset ..,?_,fun t ht ↦ (mem_filter.mp ht).2⟩
  by_contra! h
  have hs : T\L ⊆ T := sdiff_subset
  obtain ⟨t,ht,hw⟩ := rich_pair_on_dense (T\L) G he (le_trans (shadow_mono hs) hg)
      (fun t ht ↦ hc t (hs ht)) (hd.mono (by exact hs)) hi (by exact_mod_cast hA) hn h.le
  exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨hs ht,hw⟩)

end Erdos104.HeavyTriangles
