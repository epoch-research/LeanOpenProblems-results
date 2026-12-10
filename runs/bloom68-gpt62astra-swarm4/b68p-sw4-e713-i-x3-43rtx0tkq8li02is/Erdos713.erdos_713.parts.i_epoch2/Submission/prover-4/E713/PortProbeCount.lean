import Submission.E713.PortProbeAPI
import Submission.E713.PortMatch

/-! # Endpoint loads of strong probes

We charge a probe at an arc to a dart of the induced graph on the union of the
two neighborhoods; it is **not** charged to an unrestricted common-neighbor slot.
At a nonarc all triples meet the same taboo and each of its labels has three
individually bounded fibers. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- All three rerooting cutoffs use the same threshold. Taking it at least the
maximum degree turns the screen off. -/
def probeCuts (G : SimpleGraph V) (t : ℕ) (x y z a b : V) : Prop :=
  C G y z ≤ t ∧ C G a x ≤ t ∧ C G b x ≤ t

def probeFiber (P : MatchingFamily G) (t : ℕ) (x y : V) : Finset (V × V × V) :=
  univ.filter fun q => Probe P x y q.1 q.2.1 q.2.2 ∧ probeCuts G t x y q.1 q.2.1 q.2.2

def probeTotal (P : MatchingFamily G) (t : ℕ) : ℕ :=
  ∑ q : V × V, (probeFiber P t q.1 q.2).card

def probeRoots (P : MatchingFamily G) (t : ℕ) (y z a b : V) : Finset V :=
  univ.filter fun x => Probe P x y z a b ∧ probeCuts G t x y z a b

private theorem probe_triple_inj {P : MatchingFamily G} {x y : V} {q r : V × V × V}
    (hp : Probe P x y q.1 q.2.1 q.2.2) (hr : Probe P x y r.1 r.2.1 r.2.2)
    (hz : q.1 = r.1) (he : q.2.1 = r.2.1 ∨ q.2.2 = r.2.2) : q = r := by
  rcases q with ⟨z,a,b⟩
  rcases r with ⟨z',a',b'⟩
  cases hz
  apply Prod.ext
  · rfl
  apply P.unique hp.mem hr.mem
  rcases he with e|e
  · exact Or.inl e
  · exact Or.inr (Or.inr (Or.inr e))

/-- One directed dart `za` determines the entire triple. -/
theorem card_probeFiber_le_darts (P : MatchingFamily G) (t : ℕ) (x y : V) :
    (probeFiber P t x y).card ≤ Darts (G.induce
      ((G.neighborFinset x ∪ G.neighborFinset y : Finset V) : Set V)) := by
  classical
  let S := G.neighborFinset x ∪ G.neighborFinset y
  let H := G.induce (S : Set V)
  let U := (matchDarts H).image (fun p => ((p.1 : V),(p.2 : V)))
  have inc : (probeFiber P t x y).card ≤ U.card := by
    apply card_le_card_of_injOn (fun q : V × V × V => (q.1,q.2.1))
    · intro q hq
      have hp := (mem_filter.mp hq).2.1
      obtain ⟨_,_,hya,hza,_,_,_⟩ := P.spec hp.mem
      have hz : q.1 ∈ S := mem_union_left _ ((G.mem_neighborFinset ..).mpr hp.xz)
      have ha : q.2.1 ∈ S := mem_union_right _ ((G.mem_neighborFinset ..).mpr hya)
      exact mem_image.mpr ⟨(⟨_,hz⟩,⟨_,ha⟩),mem_filter.mpr ⟨mem_univ _,hza⟩,rfl⟩
    · intro q hq r hr he
      exact probe_triple_inj (mem_filter.mp hq).2.1 (mem_filter.mp hr).2.1
        (congrArg (fun u : V×V => u.1) he) (Or.inl (congrArg (fun u : V×V => u.2) he))
  exact inc.trans (card_image_le.trans_eq (card_matchDarts H))

private theorem probe_card_cap {I J : Type*} {A : Finset I} {S : Finset J} (f : I → J) (t : ℕ)
    (hf : ∀ i ∈ A, f i ∈ S ∧ S.card ≤ t) (hinj : (A : Set I).InjOn f) : A.card ≤ t := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  · exact (card_le_card_of_injOn f (fun j hj => (hf j hj).1) hinj).trans (hf i hi).2

/-- Uniform nonarc load after cutting on the three codegrees. This includes
all orientations and does not require that the taboos vary nicely with the endpoints. -/
theorem card_probeFiber_le_of_not_arc (P : MatchingFamily G) (t : ℕ) {x y : V}
    (h : ¬Arc G x y) : (probeFiber P t x y).card ≤ 3*taboo*t := by
  classical
  obtain ⟨W,hW,hit⟩ := not_arc_probe_transversal P h
  let S := probeFiber P t x y
  let Z (w : V) := S.filter (fun q => q.1 = w)
  let A (w : V) := S.filter (fun q => q.2.1 = w)
  let B (w : V) := S.filter (fun q => q.2.2 = w)
  have hz (w : V) : (Z w).card ≤ t := by
    apply probe_card_cap (S := matchCommon G y w) (fun q => q.2.1)
    · intro q hq
      obtain ⟨hs,rfl⟩ := mem_filter.mp hq
      obtain ⟨hp,hc⟩ := (mem_filter.mp hs).2
      obtain ⟨_,_,hya,hza,_,_,_⟩ := P.spec hp.mem
      exact ⟨mem_matchCommon.mpr ⟨hya,hza⟩,hc.1⟩
    · intro q hq r hr eq
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      obtain ⟨hr,he'⟩ := mem_filter.mp hr
      exact probe_triple_inj (mem_filter.mp hq).2.1 (mem_filter.mp hr).2.1 (he.trans he'.symm) (Or.inl eq)
  have ha (w : V) : (A w).card ≤ t := by
    apply probe_card_cap (S := matchCommon G w x) (fun q => q.1)
    · intro q hq
      obtain ⟨hs,rfl⟩ := mem_filter.mp hq
      obtain ⟨hp,hc⟩ := (mem_filter.mp hs).2
      obtain ⟨_,_,_,hza,_,_,_⟩ := P.spec hp.mem
      exact ⟨mem_matchCommon.mpr ⟨hza.symm,hp.xz⟩,hc.2.1⟩
    · intro q hq r hr eq
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      obtain ⟨hr,he'⟩ := mem_filter.mp hr
      exact probe_triple_inj (mem_filter.mp hq).2.1 (mem_filter.mp hr).2.1 eq (Or.inl (he.trans he'.symm))
  have hb (w : V) : (B w).card ≤ t := by
    apply probe_card_cap (S := matchCommon G w x) (fun q => q.1)
    · intro q hq
      obtain ⟨hs,rfl⟩ := mem_filter.mp hq
      obtain ⟨hp,hc⟩ := (mem_filter.mp hs).2
      obtain ⟨_,_,_,_,_,hzb,_⟩ := P.spec hp.mem
      exact ⟨mem_matchCommon.mpr ⟨hzb.symm,hp.xz⟩,hc.2.2⟩
    · intro q hq r hr eq
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      obtain ⟨hr,he'⟩ := mem_filter.mp hr
      exact probe_triple_inj (mem_filter.mp hq).2.1 (mem_filter.mp hr).2.1 eq (Or.inr (he.trans he'.symm))
  let U (w : V) := Z w ∪ (A w ∪ B w)
  have hsub : S ⊆ W.biUnion U := by
    intro q hq
    rcases hit _ _ _ (mem_filter.mp hq).2.1 with h | h | h
    · exact mem_biUnion.mpr ⟨_,h,mem_union_left _ (mem_filter.mpr ⟨hq,rfl⟩)⟩
    · exact mem_biUnion.mpr ⟨_,h,mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hq,rfl⟩))⟩
    · exact mem_biUnion.mpr ⟨_,h,mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hq,rfl⟩))⟩
  have hcard (w : V) : (U w).card ≤ 3*t := by
    have := card_union_le (Z w) (A w ∪ B w)
    have := card_union_le (A w) (B w)
    dsimp only [U]
    have := hz w
    have := ha w
    have := hb w
    omega
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ (fun w _ => hcard w)).trans
    ((Nat.mul_le_mul_right _ hW).trans_eq (by ring)))

/-- Hereditary dart control converted to an endpoint cap independent of the cutoff. -/
theorem card_probeFiber_le_hereditary (P : MatchingFamily G) (t : ℕ) (x y : V) {L hi : ℝ}
    (hL : 0 ≤ L) (hher : HereditaryBound G L) (hhi : ∀ v, (G.degree v : ℝ) ≤ hi) :
    ((probeFiber P t x y).card : ℝ) ≤ L*(2*hi)*Real.sqrt (2*hi) := by
  classical
  let S := G.neighborFinset x ∪ G.neighborFinset y
  have hS : (S.card : ℝ) ≤ 2*hi := by
    have hh : S.card ≤ G.degree x + G.degree y := card_union_le ..
    have h' : (S.card : ℝ) ≤ G.degree x + G.degree y := by exact_mod_cast hh
    linarith [hhi x,hhi y]
  have hi0 := (Nat.cast_nonneg (α := ℝ) (G.degree x)).trans (hhi x)
  have bound := card_probeFiber_le_darts P t x y
  calc
    _ ≤ (Darts (G.induce (S : Set V)) : ℝ) := by exact_mod_cast bound
    _ ≤ L*S.card*Real.sqrt S.card := hher S
    _ ≤ _ := by gcongr

/-- The global upper budget, retaining the actual arc count as a finite parameter. -/
theorem probeTotal_le (P : MatchingFamily G) (t : ℕ) {L hi : ℝ}
    (hL : 0 ≤ L) (hher : HereditaryBound G L) (hhi : ∀ v, (G.degree v : ℝ) ≤ hi) :
    (probeTotal P t : ℝ) ≤ 3*taboo*t*(Fintype.card V : ℝ)^2 +
      arcCount G*(L*(2*hi)*Real.sqrt (2*hi)) := by
  classical
  let k : ℝ := 3*taboo*t
  let d := L*(2*hi)*Real.sqrt (2*hi)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ = ∑ q : V×V, ((probeFiber P t q.1 q.2).card : ℝ) := by simp only [probeTotal,Nat.cast_sum]
    _ ≤ ∑ q : V×V, (k + if Arc G q.1 q.2 then d else 0) := by
      apply sum_le_sum
      intro q _
      by_cases ha : Arc G q.1 q.2
      · rw [if_pos ha]
        exact (card_probeFiber_le_hereditary P t _ _ hL hher hhi).trans (le_add_of_nonneg_left hk)
      · rw [if_neg ha, add_zero]
        dsimp only [k]
        exact_mod_cast card_probeFiber_le_of_not_arc P t ha
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp [arcCount,k,d,nsmul_eq_mul,sq]
      ring

/-- Count from the primary and its matched pair, then reroot at the endpoints. -/
theorem probeRootSum_le (P : MatchingFamily G) (t : ℕ) :
    (∑ yz ∈ (univ : Finset V).offDiag, ∑ ab ∈ P.M yz.1 yz.2,
      (probeRoots P t yz.1 yz.2 ab.1 ab.2).card) ≤ probeTotal P t := by
  classical
  let I := (univ : Finset V).offDiag.sigma (fun p => P.M p.1 p.2)
  let F (i : Σ _ : V×V, V×V) := (probeRoots P t i.1.1 i.1.2 i.2.1 i.2.2).image (fun x => (x,i.1.1))
  let toI (y : V) (q : V × V × V) : Σ _ : V×V, V×V := ⟨(y,q.1),q.2⟩
  let H (e : V×V) := (probeFiber P t e.1 e.2).image (toI e.2)
  have hs := match_card_swap_le I univ F H (by
    rintro ⟨⟨y,z⟩,a,b⟩ _ q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact ⟨mem_univ _,mem_image.mpr ⟨(z,a,b),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,rfl⟩⟩)
  have hsum : (∑ i ∈ I, (F i).card) = ∑ yz ∈ (univ : Finset V).offDiag,
      ∑ ab ∈ P.M yz.1 yz.2, (probeRoots P t yz.1 yz.2 ab.1 ab.2).card := by
    rw [sum_sigma]
    simp only [F,card_image_of_injective _ (Prod.mk_left_injective _)]
  rw [hsum] at hs
  exact hs.trans (sum_le_sum fun _ _ => card_image_le)

end E713.Port
