import Submission.Erdos773ConstantTransfer
import Mathlib

/-!
A two-coloring argument for hereditarily sparse finite hypergraphs, and its
application to the 3AP hypergraph of a weak Sidon set of natural numbers.
The existence proof uses a rational null vector of the incidence matrix.
It does not construct a near-linear four-distinct-free set of squares.
-/

namespace Erdos773TwoColor

open Erdos773Diagonal

/-- Extend a function on a finite set by zero outside it. -/
noncomputable def extendZero {α : Type*} [DecidableEq α] (V : Finset α)
    (x : {a // a ∈ V} → ℚ) (a : α) : ℚ :=
  if h : a ∈ V then x ⟨a,h⟩ else 0

/-- The edge-by-vertex incidence operator, over the rationals. -/
noncomputable def incidence {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α)) :
    ({a // a ∈ V} → ℚ) →ₗ[ℚ] ({e // e ∈ E} → ℚ) :=
  LinearMap.pi fun e => ∑ a ∈ e.val,
    (if h : a ∈ V then LinearMap.proj ⟨a,h⟩ else 0)

/-- The incidence map evaluates to the sum of the zero-extended coordinates
    on the edge. -/
theorem incidence_apply {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α))
    (x : {a // a ∈ V} → ℚ) (e : {e // e ∈ E}) :
    incidence V E x e = ∑ a ∈ e.val, extendZero V x a := by
  classical
  simp only [incidence, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : a ∈ V <;> simp [extendZero,h]

/-- If there are fewer edges than vertices, the incidence map has a
    nonzero rational kernel vector. -/
theorem incidence_nonzero_kernel {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α)) (h : E.card < V.card) :
    ∃ x : {a // a ∈ V} → ℚ, x ≠ 0 ∧
      ∀ e ∈ E, ∑ a ∈ e, extendZero V x a = 0 := by
  classical
  have hdim : Module.finrank ℚ ({e // e ∈ E} → ℚ) <
      Module.finrank ℚ ({a // a ∈ V} → ℚ) := by simpa using h
  have hk : (incidence V E).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨x,hne,?_⟩
  intro e he
  have hz := congrFun (LinearMap.mem_ker.mp hx) (⟨e,he⟩ : {e // e ∈ E})
  simpa [incidence_apply] using hz

/-- In a zero-sum edge, any nonzero coordinate forces both signs. -/
theorem zero_sum_edge_both_signs {α : Type*} (e : Finset α) (f : α → ℚ)
    (hs : ∑ a ∈ e, f a = 0) (hn : ∃ a ∈ e, f a ≠ 0) :
    (∃ a ∈ e, 0 < f a) ∧ (∃ b ∈ e, f b < 0) := by
  classical
  constructor
  · by_contra hpos
    have hnonpos : ∀ a ∈ e, f a ≤ 0 := by
      intro a ha
      have : ¬ 0 < f a := by intro hp; exact hpos ⟨a,ha,hp⟩
      linarith
    obtain ⟨a,ha,hne⟩ := hn
    have hneg : f a < 0 := lt_of_le_of_ne (hnonpos a ha) hne
    have hsum : 0 < ∑ a ∈ e, -f a := by
      apply Finset.sum_pos'
      · intro b hb; linarith [hnonpos b hb]
      · exact ⟨a,ha,by linarith⟩
    rw [Finset.sum_neg_distrib,hs,neg_zero] at hsum
    exact (lt_irrefl 0 hsum)
  · by_contra hneg
    have hnonneg : ∀ a ∈ e, 0 ≤ f a := by
      intro a ha
      have : ¬ f a < 0 := by intro hp; exact hneg ⟨a,ha,hp⟩
      linarith
    obtain ⟨a,ha,hne⟩ := hn
    have hpos : 0 < f a := lt_of_le_of_ne (hnonneg a ha) (Ne.symm hne)
    have hsum : 0 < ∑ a ∈ e, f a :=
      Finset.sum_pos' hnonneg ⟨a,ha,hpos⟩
    rw [hs] at hsum
    exact (lt_irrefl 0 hsum)

/-- A finite hypergraph is two-colorable if every nonempty induced
    subhypergraph has strictly fewer edges than vertices.  The two colors
    are `C` and `V \ C`.  The proof iteratively colors the positive and
    negative coordinates of an incidence-kernel vector. -/
theorem sparse_hypergraph_two_color {α : Type*} [DecidableEq α] (V : Finset α) :
    ∀ E : Finset (Finset α),
      (∀ e ∈ E, e ⊆ V) → (∀ e ∈ E, e.Nonempty) →
      (∀ U : Finset α, U ⊆ V → U.Nonempty →
        (E.filter fun e => e ⊆ U).card < U.card) →
      ∃ C : Finset α, C ⊆ V ∧ ∀ e ∈ E, ¬ e ⊆ C ∧ ¬ e ⊆ V \ C := by
  classical
  refine Finset.strongInductionOn V ?_
  intro V ih E hEV hEn hsparse
  by_cases hV : V.Nonempty
  · have hlt : E.card < V.card := by
      have hfilter : E.filter (fun e => e ⊆ V) = E :=
        Finset.filter_eq_self.mpr hEV
      simpa only [hfilter] using hsparse V (Finset.Subset.refl V) hV
    obtain ⟨x,hxne,hxs⟩ := incidence_nonzero_kernel V E hlt
    let f : α → ℚ := extendZero V x
    let W : Finset α := V.filter fun a => f a = 0
    let P : Finset α := V.filter fun a => 0 < f a
    let E' : Finset (Finset α) := E.filter fun e => e ⊆ W
    have hWV : W ⊆ V := Finset.filter_subset _ _
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hxne
    have hvne : x v ≠ 0 := by simpa using hv
    have hvf : f v.val ≠ 0 := by simpa [f,extendZero,v.property] using hvne
    have hWproper : W ⊂ V := by
      apply (Finset.ssubset_iff_of_subset hWV).2
      refine ⟨v.val,v.property,?_⟩
      intro hvW
      exact hvf (Finset.mem_filter.mp hvW).2
    have hE'W : ∀ e ∈ E', e ⊆ W := by
      intro e he
      exact (Finset.mem_filter.mp he).2
    have hE'n : ∀ e ∈ E', e.Nonempty := by
      intro e he
      exact hEn e (Finset.mem_filter.mp he).1
    have hsparse' : ∀ U : Finset α, U ⊆ W → U.Nonempty →
        (E'.filter fun e => e ⊆ U).card < U.card := by
      intro U hUW hUne
      have heq : E'.filter (fun e => e ⊆ U) = E.filter (fun e => e ⊆ U) := by
        ext e
        simp only [E',Finset.mem_filter]
        constructor
        · rintro ⟨⟨he,_⟩,heU⟩; exact ⟨he,heU⟩
        · rintro ⟨he,heU⟩; exact ⟨⟨he,heU.trans hUW⟩,heU⟩
      rw [heq]
      exact hsparse U (hUW.trans hWV) hUne
    obtain ⟨C0,hC0,hcolor⟩ := ih W hWproper E' hE'W hE'n hsparse'
    let C := P ∪ C0
    have hCV : C ⊆ V := Finset.union_subset (Finset.filter_subset _ _) (hC0.trans hWV)
    refine ⟨C,hCV,?_⟩
    intro e he
    by_cases heW : e ⊆ W
    · have he' : e ∈ E' := Finset.mem_filter.mpr ⟨he,heW⟩
      obtain ⟨hnC,hnD⟩ := hcolor e he'
      constructor
      · intro heC
        apply hnC
        intro a ha
        have haW := heW ha
        have haf : f a = 0 := (Finset.mem_filter.mp haW).2
        rcases Finset.mem_union.mp (heC ha) with haP | haC0
        · have hp : 0 < f a := (Finset.mem_filter.mp haP).2
          linarith
        · exact haC0
      · intro heD
        apply hnD
        intro a ha
        have haD := Finset.mem_sdiff.mp (heD ha)
        exact Finset.mem_sdiff.mpr ⟨heW ha,fun haC0 => haD.2 (Finset.mem_union_right P haC0)⟩
    · have hex : ∃ a ∈ e, f a ≠ 0 := by
        by_contra hn
        apply heW
        intro a ha
        apply Finset.mem_filter.mpr
        refine ⟨hEV e he ha,?_⟩
        by_contra hh
        exact hn ⟨a,ha,hh⟩
      obtain ⟨⟨a,ha,hapos⟩,⟨b,hb,hbneg⟩⟩ :=
        zero_sum_edge_both_signs e f (hxs e he) hex
      have haC : a ∈ C := Finset.mem_union_left C0 (Finset.mem_filter.mpr ⟨hEV e he ha,hapos⟩)
      have hbnotP : b ∉ P := by
        intro hbP
        have hp : 0 < f b := (Finset.mem_filter.mp hbP).2
        linarith
      have hbnotC0 : b ∉ C0 := by
        intro hbC0
        have hz : f b = 0 := (Finset.mem_filter.mp (hC0 hbC0)).2
        linarith
      have hbnotC : b ∉ C := by
        simp [C,hbnotP,hbnotC0]
      constructor
      · intro heC
        exact hbnotC (heC hb)
      · intro heD
        exact (Finset.mem_sdiff.mp (heD ha)).2 haC
  · have hVe : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    have hEe : E = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨e,he⟩
      have heV := hEV e he
      rw [hVe] at heV
      have he0 : e = ∅ := Finset.subset_empty.mp heV
      simpa [he0] using hEn e he
    subst E
    exact ⟨∅,Finset.empty_subset _,by simp⟩

/-- A finite set is an edge when it consists of the three distinct
    entries of an integer arithmetic progression. -/
def IsAPEdge (e : Finset ℕ) : Prop :=
  ∃ a b c : ℕ, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a+c=b+b ∧ e={a,b,c}

/-- All nontrivial three-term progressions contained in `S`. -/
noncomputable def apEdges (S : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact S.powerset.filter IsAPEdge

/-- Restricting an AP hypergraph to a subset gives its AP hypergraph. -/
theorem apEdges_restrict (S U : Finset ℕ) (hUS : U ⊆ S) :
    (apEdges S).filter (fun e => e ⊆ U) = apEdges U := by
  classical
  ext e
  simp only [apEdges,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨⟨_,hAP⟩,heU⟩; exact ⟨heU,hAP⟩
  · rintro ⟨heU,hAP⟩; exact ⟨⟨heU.trans hUS,hAP⟩,heU⟩

/-- In a nonempty weak Sidon set there are strictly fewer 3APs than
    vertices: every middle supports at most one, and the minimum supports
    none. -/
theorem apEdges_card_lt (S : Finset ℕ) (hS : S.Nonempty)
    (h4 : FourDistinctFree (S : Set ℕ)) : (apEdges S).card < S.card := by
  classical
  let P : Finset ℕ := S.filter fun b =>
    ∃ a ∈ S, ∃ c ∈ S, a≠b ∧ c≠b ∧ a≠c ∧ a+c=b+b
  have hwit (b : {x // x ∈ P}) :
      ∃ a ∈ S, ∃ c ∈ S, a≠b.val ∧ c≠b.val ∧ a≠c ∧ a+c=b.val+b.val :=
    (Finset.mem_filter.mp b.property).2
  let left (b : {x // x ∈ P}) : ℕ := Classical.choose (hwit b)
  have hleft (b : {x // x ∈ P}) : left b ∈ S ∧
      ∃ c ∈ S, left b≠b.val ∧ c≠b.val ∧ left b≠c ∧ left b+c=b.val+b.val :=
    Classical.choose_spec (hwit b)
  let right (b : {x // x ∈ P}) : ℕ := Classical.choose (hleft b).2
  have hprop (b : {x // x ∈ P}) :
      left b ∈ S ∧ right b ∈ S ∧ left b≠b.val ∧ right b≠b.val ∧
        left b≠right b ∧ left b+right b=b.val+b.val := by
    exact ⟨(hleft b).1, Classical.choose_spec (hleft b).2⟩
  let G : Finset (Finset ℕ) := P.attach.image fun b => {left b,b.val,right b}
  have hcover : apEdges S ⊆ G := by
    intro e he
    have hp := Finset.mem_filter.mp he
    have heS : e ⊆ S := Finset.mem_powerset.mp hp.1
    obtain ⟨a,b,c,hab,hbc,hac,heq,rfl⟩ := hp.2
    have haS : a ∈ S := heS (by simp)
    have hbS : b ∈ S := heS (by simp)
    have hcS : c ∈ S := heS (by simp)
    have hbP : b ∈ P := Finset.mem_filter.mpr ⟨hbS,⟨a,haS,c,hcS,hab,hbc.symm,hac,heq⟩⟩
    let b' : {x // x ∈ P} := ⟨b,hbP⟩
    have hh := hprop b'
    have heq' : left b'+right b'=a+c := by rw [hh.2.2.2.2.2,heq]
    rcases Erdos773ConstantTransfer.unordered_distinct_pair_unique S h4
        hh.1 haS hh.2.1 hcS hh.2.2.2.2.1 hac heq' with h | h
    · apply Finset.mem_image.mpr
      refine ⟨b',Finset.mem_attach P b',?_⟩
      simp [h.1,h.2,b']
    · apply Finset.mem_image.mpr
      refine ⟨b',Finset.mem_attach P b',?_⟩
      ext x
      simp [h.1,h.2,b',or_comm,or_left_comm]
  have hPsub : P ⊆ S := Finset.filter_subset _ _
  have hminnot : S.min' hS ∉ P := by
    intro hm
    obtain ⟨a,ha,c,hc,hab,hcb,hac,heq⟩ := (Finset.mem_filter.mp hm).2
    have hma := S.min'_le a ha
    have hmc := S.min'_le c hc
    omega
  have hPproper : P ⊂ S := by
    apply (Finset.ssubset_iff_of_subset hPsub).2
    exact ⟨S.min' hS,S.min'_mem hS,hminnot⟩
  calc
    (apEdges S).card ≤ G.card := Finset.card_le_card hcover
    _ ≤ P.attach.card := Finset.card_image_le
    _ = P.card := Finset.card_attach
    _ < S.card := Finset.card_lt_card hPproper

/-- Avoiding the three-AP edges of a weak Sidon set makes a subset
    genuinely Sidon. -/
theorem sidon_of_avoids_apEdges (S T : Finset ℕ)
    (h4 : FourDistinctFree (S : Set ℕ)) (hTS : T ⊆ S)
    (havoid : ∀ e ∈ apEdges S, ¬ e ⊆ T) : IsSidon (T : Set ℕ) := by
  classical
  have hT4 : FourDistinctFree (T : Set ℕ) := by
    intro a ha b hb c hc d hd
    exact h4 a (hTS ha) b (hTS hb) c (hTS hc) d (hTS hd)
  have hT3 : ThreeAPFree (T : Set ℕ) := by
    intro a ha b hb c hc heq
    by_cases hab : a=b
    · exact hab
    have hbc : b≠c := by intro h; apply hab; omega
    have hac : a≠c := by intro h; apply hab; omega
    have hsub : ({a,b,c} : Finset ℕ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hedge : ({a,b,c} : Finset ℕ) ∈ apEdges S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (hsub.trans hTS),?_⟩
      exact ⟨a,b,c,hab,hbc,hac,heq,rfl⟩
    exact (havoid _ hedge hsub).elim
  exact sidon_of_fourDistinctFree_threeAPFree hT4 hT3

/-- Every finite weak Sidon set of naturals is a disjoint union of two
    ordinary Sidon sets. -/
theorem fourfree_partition_sidon (S : Finset ℕ)
    (h4 : FourDistinctFree (S : Set ℕ)) :
    ∃ C : Finset ℕ, C ⊆ S ∧ IsSidon (C : Set ℕ) ∧
      IsSidon (((S \ C : Finset ℕ) : Set ℕ)) := by
  classical
  have hEV : ∀ e ∈ apEdges S, e ⊆ S := by
    intro e he
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp he).1
  have hEn : ∀ e ∈ apEdges S, e.Nonempty := by
    intro e he
    obtain ⟨a,b,c,hab,hbc,hac,heq,rfl⟩ := (Finset.mem_filter.mp he).2
    exact ⟨a,by simp⟩
  have hsparse : ∀ U : Finset ℕ, U ⊆ S → U.Nonempty →
      ((apEdges S).filter fun e => e ⊆ U).card < U.card := by
    intro U hUS hUne
    rw [apEdges_restrict S U hUS]
    apply apEdges_card_lt U hUne
    intro a ha b hb c hc d hd
    exact h4 a (hUS ha) b (hUS hb) c (hUS hc) d (hUS hd)
  obtain ⟨C,hCS,hcolor⟩ := sparse_hypergraph_two_color S (apEdges S) hEV hEn hsparse
  refine ⟨C,hCS,?_,?_⟩
  · apply sidon_of_avoids_apEdges S C h4 hCS
    intro e he
    exact (hcolor e he).1
  · apply sidon_of_avoids_apEdges S (S \ C) h4 Finset.sdiff_subset
    intro e he
    exact (hcolor e he).2

/-- A weak Sidon set has a Sidon subset of at least half its size. -/
theorem fourfree_to_sidon_half (S : Finset ℕ)
    (h4 : FourDistinctFree (S : Set ℕ)) :
    ∃ T : Finset ℕ, T ⊆ S ∧ IsSidon (T : Set ℕ) ∧ S.card ≤ 2*T.card := by
  classical
  obtain ⟨C,hCS,hC,hD⟩ := fourfree_partition_sidon S h4
  have hsum : (S \ C).card + C.card = S.card := by
    simpa [Finset.inter_eq_right.mpr hCS] using Finset.card_sdiff_add_card_inter S C
  by_cases hle : (S \ C).card ≤ C.card
  · exact ⟨C,hCS,hC,by omega⟩
  · exact ⟨S \ C,Finset.sdiff_subset,hD,by omega⟩

/-- Exact finite comparison between weak and ordinary Sidon maxima. -/
theorem maxFourDistinctFree_le_twice_sidon (S : Finset ℕ) :
    maxFourDistinctFreeCard S ≤ 2*Finset.maxSidonSubsetCard S := by
  classical
  let P := S.powerset.filter fun T : Finset ℕ => FourDistinctFree (T : Set ℕ)
  have he : (∅ : Finset ℕ) ∈ P := by dsimp [P,FourDistinctFree]; simp
  obtain ⟨U,hUP,hmax⟩ := Finset.exists_mem_eq_sup P ⟨∅,he⟩ Finset.card
  have hsub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hUP).1
  have h4 : FourDistinctFree (U : Set ℕ) := (Finset.mem_filter.mp hUP).2
  obtain ⟨T,hTU,hTsid,hcard⟩ := fourfree_to_sidon_half U h4
  have hTmax : T.card ≤ Finset.maxSidonSubsetCard S := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hTU.trans hsub),hTsid⟩
  have hmax' : maxFourDistinctFreeCard S = U.card := by
    change P.sup Finset.card = U.card
    exact hmax
  rw [hmax']
  exact hcard.trans (Nat.mul_le_mul_left 2 hTmax)

/-- Four-distinct-free square roots split into two root classes, each
    of whose squares is Sidon. -/
theorem roots_fourfree_partition_sidon (A : Finset ℕ)
    (hroot : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a^2+b^2≠c^2+d^2) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      IsSidon (((B.image (fun n : ℕ => n^2)) : Finset ℕ) : Set ℕ) ∧
      IsSidon ((((A \ B).image (fun n : ℕ => n^2)) : Finset ℕ) : Set ℕ) := by
  classical
  let sq : ℕ → ℕ := fun n => n^2
  let S := A.image sq
  have hinj : Function.Injective sq := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  have hS4 : FourDistinctFree (S : Set ℕ) := by
    intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw heq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    have hab : a≠b := by intro h; exact hxy (congrArg sq h)
    have hac : a≠c := by intro h; exact hxz (congrArg sq h)
    have had : a≠d := by intro h; exact hxw (congrArg sq h)
    have hbc : b≠c := by intro h; exact hyz (congrArg sq h)
    have hbd : b≠d := by intro h; exact hyw (congrArg sq h)
    have hcd : c≠d := by intro h; exact hzw (congrArg sq h)
    exact (hroot a ha b hb c hc d hd hab hac had hbc hbd hcd) heq
  obtain ⟨T,hTS,hT,hD⟩ := fourfree_partition_sidon S hS4
  let B : Finset ℕ := A.filter fun n => sq n ∈ T
  have hBT : B.image sq = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp (hTS hy)
      apply Finset.mem_image.mpr
      refine ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,hxy⟩
      simpa [hxy] using hy
  have hDB : (A \ B).image sq = S \ T := by
    rw [Finset.image_sdiff A B hinj,hBT]
  refine ⟨B,Finset.filter_subset _ _,?_,?_⟩
  · simpa [sq,hBT] using hT
  · simpa [sq,hDB] using hD

/-- Four-distinct-free square roots contain a root subset of at least half
    their size whose squares are Sidon. -/
theorem roots_fourfree_to_sidon_half (A : Finset ℕ)
    (hroot : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a^2+b^2≠c^2+d^2) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      IsSidon (((B.image (fun n : ℕ => n^2)) : Finset ℕ) : Set ℕ) ∧
      A.card ≤ 2*B.card := by
  classical
  obtain ⟨B,hBA,hB,hD⟩ := roots_fourfree_partition_sidon A hroot
  have hsum : (A \ B).card + B.card = A.card := by
    simpa [Finset.inter_eq_right.mpr hBA] using Finset.card_sdiff_add_card_inter A B
  by_cases hle : (A \ B).card ≤ B.card
  · exact ⟨B,hBA,hB,by omega⟩
  · exact ⟨A \ B,Finset.sdiff_subset,hD,by omega⟩

end Erdos773TwoColor
