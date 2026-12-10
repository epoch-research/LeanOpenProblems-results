import Submission.Scratch28.SpecBridge
import Submission.Scratch28.Boundary
import Submission.Scratch28.Reframe

/-! Projective normalization end to end, for the ordered incidence data actually extracted from
Erdos101. The angular-boundary branch uses the independently verified uniform near-axis theorem.
All unmarked pencils remain capped in the normalized chart. -/
noncomputable section
open Finset E101Boundary E101SlopeChart E101SpecBridge

namespace E101Normalize

/-- Near-axis coefficient families in the ordinary graph and reciprocal-graph coordinates. -/
structure AxisWitness (n : ℕ) (ε : ℝ) where
  P : Finset Pt
  A : Finset Pt
  B : Finset Pt
  cardA : A.card ≤ n
  cardB : B.card ≤ n
  boundA : ∀ q ∈ A, |q.1| ≤ ε
  boundB : ∀ q ∈ B, |q.1| ≤ ε
  incidentA : ∀ z ∈ P, 2 ≤ (A.filter (fun q => z.2 = q.1*z.1+q.2)).card
  incidentB : ∀ z ∈ P, 2 ≤ (B.filter (fun q => z.1 = q.1*z.2+q.2)).card

/-- Can be discharged directly by `Erdos101.NearAxisGap.uniform_aperture_families`. -/
def NearAxisBound : Prop := ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ n ≥ n₀, ∀ ε : ℝ, ε ≤ ε₀ → ∀ W : AxisWitness n ε, (W.P.card : ℝ) < δ * (n:ℝ)^2

/-- A bad-shape subfamily forces a large genuine 2+2 near-axis arrangement of physical names. -/
theorem axis_witness (D : OrderedDual) {s : Finset Pt} (hsub : s ⊆ D.P) (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hbad : ∀ e ∈ s, shape (D.x e 0) (D.x e 1) (D.x e 2) (D.x e 3) ≤ boundaryTolerance (ε^4) ∨
        1-shape (D.x e 0) (D.x e 1) (D.x e 2) (D.x e 3) ≤ boundaryTolerance (ε^4)) :
    ∃ W : AxisWitness D.S.card ε, s.card ^ 2 ≤ 576*D.S.card^2*W.P.card := by
  classical
  obtain ⟨p,R,hR,T,hTs,hbig,hthin⟩ := exists_boundary_chart s hs D.x (fun i j hij =>
    (D.pair_inj i j hij).mono hsub) hε hε1 (fun e he => D.separated e (hsub he)) hbad
    (fun i => (card_le_card (image_subset_image hsub)).trans (D.slot_card_le i))
  let t := p.probe D.t D.u D.v
  let F := fun z : Pt => (z.1,(z.2-t*z.1)/R)
  let H := fun q : Pt => ((q.1-t)/R,q.2/R)
  let V := fun q : Pt => (R/(q.1-t),-q.2/(q.1-t))
  let A := (D.S.image H).filter (fun q => |q.1|≤ε)
  let B := (D.S.image V).filter (fun q => |q.1|≤ε)
  have fi : Function.Injective F := fun z w he => by
    have h1 := congrArg Prod.fst he
    change z.1 = w.1 at h1
    have h2 : (z.2-t*z.1)/R=(w.2-t*w.1)/R := congrArg Prod.snd he
    rw [h1,div_left_inj' hR.ne'] at h2
    exact Prod.ext h1 (by linarith)
  let W : AxisWitness D.S.card ε := {
    P := T.image F, A := A, B := B, cardA := (card_filter_le ..).trans card_image_le,
    cardB := (card_filter_le ..).trans card_image_le,
    boundA := fun _ h => (mem_filter.mp h).2, boundB := fun _ h => (mem_filter.mp h).2,
    incidentA := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      have hep := hsub (hTs he)
      have h (i : Fin 2) : H (D.l e (p.near i)) ∈ A.filter (fun q => (F e).2 = q.1*(F e).1+q.2) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem H (D.on_slot e hep _).1,(hthin e he).1 i⟩,
          (actual_equations (c := t) hR (D.on_slot e hep _).2).1⟩
      refine one_lt_card.mpr ⟨_,h 0,_,h 1,?_⟩
      intro heq
      have heq' : (D.x e (p.near 0)-t)/R = (D.x e (p.near 1)-t)/R := congrArg Prod.fst heq
      rw [div_left_inj' hR.ne',sub_left_inj] at heq'
      exact (by decide : (0:Fin 2) ≠ 1) (p.near_inj ((D.strictMono hep).injective heq')),
    incidentB := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      have hep := hsub (hTs he)
      have h (j : Fin 2) : V (D.l e (p.far j)) ∈ B.filter (fun q => (F e).1=q.1*(F e).2+q.2) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem V (D.on_slot e hep _).1,
          ((hthin e he).2 j).2⟩,?_⟩
        have hv := (actual_equations (c := t) hR (D.on_slot e hep (p.far j)).2).2 ((hthin e he).2 j).1
        dsimp only [F,V]; simpa only [neg_div, sub_eq_add_neg] using hv
      refine one_lt_card.mpr ⟨_,h 0,_,h 1,?_⟩
      intro heq
      have heq' : R/(D.x e (p.far 0)-t)=R/(D.x e (p.far 1)-t) := congrArg Prod.fst heq
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_right_inj' hR.ne', inv_inj,sub_left_inj] at heq'
      exact (by decide : (0:Fin 2) ≠ 1) (p.far_inj ((D.strictMono hep).injective heq')) }
  refine ⟨W,?_⟩
  change s.card^2 ≤ 576*D.S.card^2*(T.image F).card
  simpa only [card_image_of_injective _ fi] using hbig

def shapeAt (D : OrderedDual) (z : Pt) : ℝ := shape (D.x z 0) (D.x z 1) (D.x z 2) (D.x z 3)

def boundary (D : OrderedDual) (k : ℝ) : Finset Pt := D.P.filter (fun z => shapeAt D z ≤ k ∨ 1-shapeAt D z ≤ k)

/-- At positive density a uniform (δ-dependent, not configuration-dependent) positive
tolerance excludes all but δ n² of the positions with shapes near the boundary. -/
theorem negligible_boundary (H : NearAxisBound) {δ : ℝ} (hδ : 0<δ) :
    ∃ k > 0, ∃ n₀ : ℕ, ∀ D : OrderedDual, n₀ ≤ D.S.card → ((boundary D k).card : ℝ) < δ*(D.S.card : ℝ)^2 := by
  obtain ⟨n₀,ε₀,hε₀,hH⟩ := H (δ^2/576) (by positivity)
  let ε := min ε₀ (1/2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε1 : ε < 1 := (min_le_right ..).trans_lt (by norm_num)
  refine ⟨_,boundaryTolerance_pos (pow_pos hε 4),max n₀ 1,?_⟩
  intro D hN
  have hn : 0 < D.S.card := lt_of_lt_of_le (by norm_num : 0<1) ((le_max_right ..).trans hN)
  have hn' : (0 : ℝ) < D.S.card := Nat.cast_pos.mpr hn
  let s := boundary D (boundaryTolerance (ε^4))
  change (s.card : ℝ) < _
  by_contra! h
  have hs : s.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < δ*(D.S.card : ℝ)^2) h))
  obtain ⟨W,hW⟩ := axis_witness D (filter_subset ..) hs hε hε1 (fun e he => (mem_filter.mp he).2)
  have hW' : (s.card : ℝ)^2 ≤ 576*(D.S.card : ℝ)^2*(W.P.card : ℝ) := by exact_mod_cast hW
  have hw := hH D.S.card ((le_max_left ..).trans hN) ε (min_le_left ..) W
  have hh := mul_lt_mul_of_pos_left hw (by positivity : 0 < 576*(D.S.card : ℝ)^2)
  have hh' : (δ*(D.S.card : ℝ)^2)^2 ≤ (s.card : ℝ)^2 := by gcongr
  nlinarith only [hh,hh',hW']

open E101Reframe

/-- Positive density among ordered quartets survives a genuine projective rechart into four
fixed-mesh separated bands. All unretained names are removed when forming the new roster. -/
theorem extract_bands (H : NearAxisBound) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k > 0, ∃ c > 0, ∃ N : ℕ, ∀ D : OrderedDual, N ≤ D.S.card →
      δ*(D.S.card : ℝ)^2 ≤ D.P.card →
      ∃ D' : OrderedDual, D'.S.card ≤ D.S.card ∧ c*(D.S.card:ℝ)^2 ≤ D'.P.card ∧
        ∃ q : Fin 4 → Fin (gridSize k + 1), QuantizedBands k q D' := by
  classical
  obtain ⟨k,hk,N,hbd⟩ := negligible_boundary H (half_pos hδ)
  let M : ℝ := gridSize k + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨k,hk,δ^2/(16*M^4),by positivity,max N 1,?_⟩
  intro D hN hd
  let s := D.P \ boundary D k
  have hn : (0 : ℝ) < D.S.card := Nat.cast_pos.mpr (by have := (le_max_right N 1).trans hN; omega)
  have hsize : δ*(D.S.card : ℝ)^2/2 ≤ s.card := by
    have hadd : s.card+(boundary D k).card=D.P.card := card_sdiff_add_card_eq_card (filter_subset ..)
    have hcast : (s.card : ℝ)+(boundary D k).card = D.P.card := by exact_mod_cast hadd
    linarith only [hd,hcast,hbd D ((le_max_left ..).trans hN)]
  have hs : s.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hsize))
  have hsub : s ⊆ D.P := sdiff_subset
  have hshape (z) (hz : z∈s) : k ≤ shapeAt D z ∧ shapeAt D z ≤ 1-k := by
    have hnot := (mem_sdiff.mp hz).2
    have hgood : ¬(shapeAt D z ≤ k ∨ 1-shapeAt D z ≤ k) := fun h => hnot (mem_filter.mpr ⟨hsub hz,h⟩)
    push Not at hgood
    exact ⟨hgood.1.le,by linarith only [hgood.2]⟩
  obtain ⟨D',hS,hP,hspec,_⟩ := exists_quantized_reframe D hsub hs hk hshape
  refine ⟨D',hS,?_,hspec⟩
  have hP' : (s.card : ℝ)^2 ≤ 4*(D.S.card:ℝ)^2*M^4*(D'.P.card:ℝ) := by dsimp [M]; exact_mod_cast hP
  have hsize' : (δ*(D.S.card : ℝ)^2/2)^2 ≤ (s.card : ℝ)^2 := by gcongr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a := (D.S.card:ℝ)^2) _ (sq_pos_of_pos hn)
  nlinarith only [hsize',hP']

lemma roster_pair_bound (D : OrderedDual) : D.P.card ≤ D.S.card^2 := by
  have hj : Set.InjOn (fun z => (D.l z 0,D.l z 1)) (D.P:Set Pt) := by
    intro z hz w hw h
    exact D.pair_inj 0 1 (by decide) hz hw (congrArg (fun q : Pt×Pt => (q.1.1,q.2.1)) h)
  have hsubset : D.P.image (fun z => (D.l z 0,D.l z 1)) ⊆ D.S ×ˢ D.S := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨(D.on_slot z hz _).1,(D.on_slot z hz _).1⟩
  simpa only [card_product,sq,card_image_of_injOn hj] using card_le_card hsubset

open Filter Asymptotics E101FrontData

/-- The fixed-band countersequence extracted from the exact Spec. ALL configurations share one
specified four-cell palette and a single positive density. The only other input is the uniform
near-axis theorem, available separately without the no-five condition. -/
theorem normalized_countersequence (H : NearAxisBound)
    (h : ¬(fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n:ℝ)^2)) :
    ∃ k > 0, ∃ q : Fin 4 → Fin (gridSize k+1), ∃ δ > 0, ∃ D : ℕ → OrderedDual,
      (∀ n, n ≤ (D n).S.card ∧ δ*((D n).S.card:ℝ)^2 ≤ (D n).P.card ∧ QuantizedBands k q (D n)) := by
  classical
  obtain ⟨K,hK,hw⟩ := arbitrarily_large_dual_geometry h
  have hK' : (0:ℝ)<K := Nat.cast_pos.mpr hK
  obtain ⟨k,hk,c,hc,N,hb⟩ := extract_bands H (one_div_pos.mpr hK')
  let Claim (q : Fin 4 → Fin (gridSize k+1)) (n : ℕ) := ∃ D : OrderedDual,
    n≤D.S.card ∧ c*(D.S.card:ℝ)^2≤D.P.card ∧ QuantizedBands k q D
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ q, Claim q n := by
    apply Filter.Eventually.frequently
    refine Eventually.of_forall fun n => ?_
    let m : ℕ := ⌈(n:ℝ)^2/c⌉₊
    obtain ⟨D₀,A,z,_,_,_,_,hsize,hρ⟩ := hw (max N m)
    have hρ' : (D₀.S.card:ℝ)^2 < (K:ℝ)*D₀.P.card := by exact_mod_cast hρ
    obtain ⟨D,hlen,hcnt,q,hband⟩ := hb D₀ ((le_max_left ..).trans hsize) (by
      rw [one_div,inv_mul_eq_div,div_le_iff₀ hK']; linarith only [hρ'])
    refine ⟨q,D,?_,le_trans ?_ hcnt,hband⟩
    · have h1 : (n : ℝ)^2/c ≤ D₀.S.card :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hsize))
      have h2 : (n:ℝ)^2 ≤ c*(D₀.S.card:ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hc).mp h1
      have h3 : D₀.S.card ≤ D₀.S.card^2 := Nat.le_self_pow (by decide) _
      have h4 : (D.P.card:ℝ) ≤ (D.S.card:ℝ)^2 := by exact_mod_cast roster_pair_bound D
      have h5 : (n:ℝ)^2 ≤ (D.S.card:ℝ)^2 := h2.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hc.le).trans (hcnt.trans h4))
      have hnD : (n:ℝ) ≤ D.S.card := by exact (sq_le_sq₀ (by positivity) (by positivity)).mp h5
      exact_mod_cast hnD
    · gcongr
  obtain ⟨q,hq⟩ := frequently_exists.mp hfreq
  have hex (n : ℕ) : ∃ D : OrderedDual, n≤D.S.card ∧ c*(D.S.card:ℝ)^2≤D.P.card ∧ QuantizedBands k q D := by
    obtain ⟨m,hm,D,hD₁,hD₂,hD₃⟩ := frequently_atTop.mp hq n
    exact ⟨D,hm.trans hD₁,hD₂,hD₃⟩
  choose D hD using hex
  exact ⟨k,hk,q,c,hc,D,hD⟩

#print axioms negligible_boundary
#print axioms extract_bands
#print axioms normalized_countersequence

end E101Normalize
