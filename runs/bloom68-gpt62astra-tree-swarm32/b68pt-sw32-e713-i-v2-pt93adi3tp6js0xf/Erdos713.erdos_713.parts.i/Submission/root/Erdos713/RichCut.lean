import Submission.Erdos713.Preclean
/-! # Converting a rich-support embedding theorem into a sharp stable-link cap -/
namespace Erdos713.BoolNet
open Finset SimpleGraph E713 E713.Pattern Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false

/-- No edge can support `s+1` internally vertex-disjoint ears. -/
def earFree {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ x y, G.Adj x y → ¬HasManyEars G x y (s+1)

/-- Exact interface for the fine-embedding input. -/
def RichHyp (F : Pattern) (k : ℕ) : Prop :=
  ∀ (a β M B ν : ℝ), 0 < a → 0 < β → 0 < M → 0 < B → 0 < ν →
    ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (s : ℕ),
    earFree G s → (s:ℝ) ≤ B*t → ∀ (T : Finset (Fin n)) (D : SimpleGraph T) (Δ : ℝ),
    D ≤ G.induce (T : Set (Fin n)) → ν*n ≤ T.card → β*Real.sqrt ((t:ℝ)*n) ≤ Δ →
    Δ ≤ M*Real.sqrt ((t:ℝ)*n) → (∀ x, (D.degree x:ℝ) ≤ Δ ∧ a*Δ ≤ D.degree x) →
    (∀ x, (G.degree x:ℝ) ≤ Δ) →
    (∀ x y, D.Adj x y → HasManyEars G x.val y.val (2*(t+1)+1+Fintype.card (Core F k))) →
    F.graph k t ⊑ G

/-- Peeling vertices of degree smaller than `b` retains a linear size support
in any graph with average degree at least `4*b` and maximum degree `Δ`. -/
private theorem cut_support {V : Type*} [Fintype V] (G : SimpleGraph V) (b Δ : ℝ)
    (hb : 0 ≤ b) (hd : ∀ x, (G.degree x : ℝ) ≤ Δ)
    (hs : 4*b*Fintype.card V ≤ ∑ x, (G.degree x:ℝ)) :
    ∃ S : Finset V, 2*b*Fintype.card V ≤ S.card*Δ ∧
      ∀ x : S, b ≤ ((G.induce (S:Set V)).degree x:ℝ) ∧ ((G.induce (S:Set V)).degree x:ℝ) ≤ Δ := by
  classical
  let score (s : Finset V) := arcCount G s - 2*b*s.card
  obtain ⟨S,hS,hmax⟩ := (univ : Finset (Finset V)).exists_max_image score ⟨∅,mem_univ _⟩
  have he : 2*b*Fintype.card V ≤ score S := by
    refine le_trans ?_ (hmax univ (mem_univ _))
    dsimp [score]; rw [arcCount_univ]
    have hsum : (∑ x, (G.degree x:ℝ)) = 2*(G.edgeFinset.card:ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
    linarith
  have hmaxD (v : V) : degreeIn G S v ≤ Δ := by
    refine (degreeIn_mono G (subset_univ S) v).trans ?_
    have he : degreeIn G univ v = (G.degree v:ℝ) := by
      rw [degreeIn_eq_card,← G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
    rw [he]; exact hd v
  refine ⟨S,?_,?_⟩
  · calc _ ≤ score S := he
         _ ≤ arcCount G S := by dsimp [score]; exact sub_le_self _ (by positivity)
         _ ≤ _ := by simpa only [arcCount,cutCount,sum_const,nsmul_eq_mul] using
                       sum_le_sum (s:=S) fun v _ => hmaxD v
  · intro x; rw [← degreeIn_induce]
    refine ⟨?_,hmaxD _⟩
    have hdel := hmax (S.erase x.val) (mem_univ _)
    have hc : ((S.erase x.val).card:ℝ)+1 = (S.card:ℝ) := by exact_mod_cast card_erase_add_one x.prop
    have hd := arcCount_erase G S x.val x.prop
    dsimp [score] at hdel
    nlinarith only [hd,hdel,congrArg (fun y:ℝ=>2*b*y) hc]

private abbrev fineK (F : Pattern) (k t : ℕ) := 2*(t+1)+Fintype.card (Core F k)

/-- The high part inside a bounded degree graph is light in edge count, provided
any positive-density bounded-degree rich core causes a forbidden embedding. -/
private theorem rich_part_small (F : Pattern) (k t n : ℕ) (G : SimpleGraph (Fin n))
    (hfree : (F.graph k t).Free G) (c M : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hd : ∀ x, (G.degree x:ℝ) ≤ M*Real.sqrt ((t:ℝ)*n)) (ht : 0 < t) (hn : 0 < n)
    (h : ∀ (T : Finset (Fin n)) (D : SimpleGraph T), D ≤ G.induce (T:Set (Fin n)) →
      (2*c/M)*n ≤ T.card → (∀ x, (D.degree x:ℝ) ≤ M*Real.sqrt ((t:ℝ)*n) ∧
        (c/M)*(M*Real.sqrt ((t:ℝ)*n)) ≤ D.degree x) →
      (∀ x y, D.Adj x y → HasManyEars G x.val y.val (2*(t+1)+1+Fintype.card (Core F k))) → F.graph k t ⊑ G) :
    ((heavyEarGraph G (fineK F k t)).edgeFinset.card:ℝ) ≤ 2*c*n*Real.sqrt ((t:ℝ)*n) := by
  classical
  let D := heavyEarGraph G (fineK F k t)
  have hDG : D ≤ G := heavyEarGraph_le G _
  let q := Real.sqrt ((t:ℝ)*n)
  have hq : 0 < q := by dsimp [q]; positivity
  by_contra! hbig
  have hdeg : ∀v, (D.degree v:ℝ) ≤ M*q := fun v =>
    (show (D.degree v:ℝ) ≤ (G.degree v:ℝ) by exact_mod_cast degree_le_of_le (v:=v) hDG).trans (hd _)
  have hsum : (∑v, (D.degree v:ℝ)) = 2*(D.edgeFinset.card:ℝ) := by exact_mod_cast D.sum_degrees_eq_twice_card_edges
  obtain ⟨S,hS,hs⟩ := cut_support D (c*q) (M*q) (by positivity) hdeg (by
    rw [Fintype.card_fin,hsum]
    change _ ≤ 2*(((heavyEarGraph G (fineK F k t)).edgeFinset.card):ℝ)
    dsimp [q]; linarith only [hbig])
  rw [Fintype.card_fin] at hS
  apply hfree (h S (D.induce (S:Set (Fin n))) (fun _ _ hd => hDG hd) ?_ ?_ ?_)
  · apply (mul_le_mul_iff_left₀ (show 0 < M*q by positivity)).mp
    convert hS using 1 <;> first | rfl | (field_simp)
  · intro x; refine ⟨(hs x).2,?_⟩
    rw [show c / M * (M * Real.sqrt ((t:ℝ)*n)) = c*q by dsimp [q]; field_simp]
    exact (hs x).1
  · intro x y hxy
    change D.Adj x.val y.val at hxy
    simpa only [fineK,Nat.add_right_comm] using hxy.2

/-- For all large fixed multiplicities, then all sufficiently large orders, one can
lose arbitrarily few edges at the natural scale and make every surviving link fit in
the stable (`2*t`) matching budget (up to any prescribed relative tolerance). -/
theorem stable_trim (F : Pattern) (k : ℕ) (hk : 5 ≤ k) (rich : RichHyp F k) (δ γ : ℝ)
    (hδ : 0 < δ) (hγ : 0 < γ) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (F.graph k t).Free G →
      ∃ J : SimpleGraph (Fin n), J ≤ G ∧
        (G.edgeFinset.card:ℝ) ≤ J.edgeFinset.card + δ*n*Real.sqrt ((t:ℝ)*n) ∧
        ∀ x y, J.Adj x y → ∀ r : ℕ, HasManyEars J x y r → (r:ℝ) ≤ (2+γ)*t := by
  classical
  obtain ⟨C,hC,A,hA,hCoarse⟩ := coarse_preclean_trim F k (by omega)
  let c := δ / 4
  have hc : 0 < c := by dsimp [c]; positivity
  let M : ℝ := A / c
  have hM : 0 < M := by dsimp [M]; positivity
  have haM : (A:ℝ) / M = c := by dsimp [M]; field_simp
  have hNat : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hscale := ((Real.tendsto_sqrt_atTop.comp hNat).const_mul_atTop hc).eventually_ge_atTop C
  have hcut := (hNat.const_mul_atTop hγ).eventually_ge_atTop ((Fintype.card (Core F k):ℝ)+2)
  filter_upwards [rich (c/M) M M A (2*c/M) (by positivity) hM hM (by exact_mod_cast hA) (by positivity),
    eventually_gt_atTop (0:ℕ),hscale,hcut] with t htr ht hCt hKt
  filter_upwards [htr,eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro G hfree
  obtain ⟨I,hIG,hloss,hlo,hD⟩ := hCoarse hn' ht M hM G hfree
  have hfreeI : (F.graph k t).Free I := fun f => hfree (f.trans_le hIG)
  have hfl : earFree I (A*t) := fun x y hxy hm => hlo x y hxy (hasManyEars_mono hIG hm)
  have h := hn I (A*t) hfl (by norm_num) 
  have hsmall := rich_part_small F k t n I hfreeI c M hc hM hD ht hn' (fun T D hDI hS hg hH =>
    h T D _ hDI hS le_rfl le_rfl hg hD hH)
  obtain ⟨J,hJI,hcard,hlo',-⟩ := remove_heavy_ear_graph I (fineK F k t)
  refine ⟨J,hJI.trans hIG,?_,?_⟩
  · have hl' : (I.edgeFinset.card:ℝ) ≤ J.edgeFinset.card + 2*c*n*Real.sqrt ((t:ℝ)*n) :=
      (show (I.edgeFinset.card:ℝ) ≤ (J.edgeFinset.card:ℝ) + (heavyEarGraph I (fineK F k t)).edgeFinset.card by exact_mod_cast hcard.le).trans (add_le_add_right hsmall _)
    have hC' : C*(n:ℝ)*Real.sqrt n ≤ (c*Real.sqrt t)*n*Real.sqrt n := by gcongr; exact hCt
    rw [Real.sqrt_mul (by positivity : 0 ≤ (t:ℝ))] at hl' ⊢
    rw [haM] at hloss
    dsimp [c] at hl' hC' hloss
    linarith only [hloss,hC',hl']
  · intro x y hxy r hme
    have hr : r ≤ fineK F k t := by
      by_contra! hr
      exact hlo' x y hxy (hasManyEars_antitone hr (hasManyEars_mono hJI hme))
    have hK : (fineK F k t:ℝ) ≤ (2+γ)*t := by
      dsimp [fineK]; push_cast
      linarith
    exact (show (r:ℝ) ≤ (fineK F k t : ℝ) by exact_mod_cast hr).trans hK

/-- Density is retained to any fixed stable-link accuracy. -/
theorem stable_support (F : Pattern) (k : ℕ) (hk : 5 ≤ k) (rich : RichHyp F k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (F.graph k t).Free G →
      (1-ε/10)*n*Real.sqrt ((t:ℝ)*n) < 2*(G.edgeFinset.card:ℝ) →
      ∃ J : SimpleGraph (Fin n), J ≤ G ∧
        (1-ε)*n*Real.sqrt ((t:ℝ)*n) ≤ ∑ v, (J.degree v:ℝ) ∧
        ∀ x y, J.Adj x y → ∀ r : ℕ, HasManyEars J x y r → (r:ℝ) ≤ (2+ε)*t := by
  classical
  filter_upwards [stable_trim F k hk rich (ε/4) ε (by positivity) hε] with t ht
  filter_upwards [ht] with n hn
  intro G hfree hG
  obtain ⟨J,hJG,hE,hme⟩ := hn G hfree
  refine ⟨J,hJG,?_,hme⟩
  have hsum : (∑v, (J.degree v:ℝ)) = 2*(J.edgeFinset.card:ℝ) := by exact_mod_cast J.sum_degrees_eq_twice_card_edges
  rw [hsum]
  linarith only [hE,hG,show 0≤ε*n*Real.sqrt ((t:ℝ)*n) by positivity]

end Erdos713.BoolNet
