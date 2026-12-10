import Submission.ShearedWeb12

/-! Acyclic initial reduction. The two local abbreviations below are definitionally equal
to the official quantities, so the reduction applies before or after `Submission.Spec`
without importing either of its theorems. The finite sector and uniform-supremum arguments
are the proofs from Separated24 and PositiveBridge26. -/
namespace Erdos101.SpecBoundary14
open EuclideanGeometry Filter Asymptotics
noncomputable abbrev linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

/--
The maximum number of lines containing exactly $4$ points among all sets $S$ of $n$
points in $\mathbb{R}^2$ satisfying the condition that no five points are collinear.
-/
noncomputable abbrev numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

theorem fourMax_isLittleO_of_uniform (h : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ S : Set ℝ², N ≤ S.ncard → S.Finite → NonCollinearFor 5 S →
      ((linesWithPointsFor 4 S).ncard : ℝ) ≤ ε * (S.ncard : ℝ)^2) :
    (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  refine isLittleO_iff.mpr ?_
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (numLinesWithFourPointMax n : ℝ) by positivity), abs_of_nonneg (show 0 ≤ (n : ℝ)^2 by positivity)]
  calc
    (numLinesWithFourPointMax n : ℝ) ≤ (⌊ε * (n : ℝ)^2⌋₊ : ℕ) := by
      apply Nat.cast_le.mpr
      apply csSup_le'
      rintro _ ⟨S, rfl, hFin, hNoFive, rfl⟩
      exact Nat.le_floor (hN S hn hFin hNoFive)
    _ ≤ ε * (n : ℝ)^2 := Nat.floor_le (by positivity)

namespace OrderedSectors
open Finset

/-- If every pair is in at most one 4-edge and the number of 4-edges has positive
quadratic density, four disjoint consecutive intervals of ranks contain a
positive proportion of the edges in the specified order. -/
theorem rankSeparatedOfDense {H : Type*} [Fintype H] {n K : ℕ} (hk : 0 < K)
    (hn : 4*K ≤ n) (q : H → Fin 4 → Fin n) (hq : ∀ e, StrictMono (q e))
    (hpair : ∀ {e e' : H} {i j k l : Fin 4}, i < j → k < l →
      q e i = q e' k → q e j = q e' l → e = e')
    (hd : n^2 ≤ K * Fintype.card H) :
    ∃ (F : Finset H) (J : Fin 4 → Fin (4*K+1)),
      StrictMono J ∧ Fintype.card H ≤ (2 * (4*K+1)^4) * F.card ∧
      (∀ e ∈ F, ∀ i, (q e i).val / (n / (4*K) + 1) = (J i).val) ∧
      (∀ e ∈ F, ∀ e' ∈ F, ∀ i j, i < j → q e i < q e' j) := by
  classical
  let d := 4*K
  let w := n/d+1
  have hdpos : 0 < d := by dsimp [d]; omega
  have hwpos : 0 < w := Nat.succ_pos _
  have hnd : n < d*w := by
    have hmod := Nat.mod_lt n hdpos
    have hsum := Nat.mod_add_div n d
    simp only [w, Nat.mul_add, Nat.mul_one]
    omega
  let bin (a : Fin n) : Fin (d+1) := ⟨a.val / w, by
    have h1 := (Nat.div_lt_iff_lt_mul hwpos).mpr (a.isLt.trans hnd)
    omega⟩
  have hbinMono : Monotone bin := by
    intro a a' haa
    exact Nat.div_le_div_right (show a.val ≤ a'.val from haa)
  let tag (e : H) (i : Fin 4) := bin (q e i)
  let good := univ.filter (fun e => StrictMono (tag e))
  let bad := univ.filter (fun e => ¬ StrictMono (tag e))
  have ht : good.card + bad.card = Fintype.card H := by
    simpa [good,bad] using Finset.card_filter_add_card_filter_not (s := (univ : Finset H)) (fun e => StrictMono (tag e))
  have badPair (e : {e // e ∈ bad}) : ∃ i j, i < j ∧ bin (q e.val i) = bin (q e.val j) := by
    have he : ¬ StrictMono (tag e.val) := (mem_filter.mp e.prop).2
    have hm : Monotone (tag e.val) := hbinMono.comp (hq e.val).monotone
    by_contra h
    apply he
    intro i j hij
    exact lt_of_le_of_ne (hm hij.le) (fun h' => h ⟨i,j,hij,h'⟩)
  choose i j hij heq using badPair
  let key (e : {e // e ∈ bad}) : Fin n × Fin w :=
    (q e.val (i e), ⟨(q e.val (j e)).val % w, Nat.mod_lt _ hwpos⟩)
  have hkinj : Function.Injective key := by
    intro e f h
    have hfst : q e.val (i e) = q f.val (i f) := congrArg Prod.fst h
    have hfmod : (q e.val (j e)).val % w = (q f.val (j f)).val % w := congrArg (fun z : Fin n × Fin w => z.2.val) h
    have hfd : (q e.val (j e)).val / w = (q f.val (j f)).val / w :=
      congrArg Fin.val ((heq e).symm.trans ((congrArg bin hfst).trans (heq f)))
    have hs : q e.val (j e) = q f.val (j f) := Fin.ext <| by
      have h1 := Nat.mod_add_div (q e.val (j e)).val w
      have h2 := Nat.mod_add_div (q f.val (j f)).val w
      rw [hfmod,hfd] at h1
      exact h1.symm.trans h2
    exact Subtype.ext (hpair (hij e) (hij f) hfst hs)
  have hb : bad.card ≤ n*w := by simpa using Fintype.card_le_of_injective key hkinj
  have hkw : 2*K*w ≤ n := by
    have h1 := Nat.mul_div_le n d
    dsimp [w]
    dsimp [d] at h1 ⊢
    nlinarith
  have hh : 2 * bad.card ≤ Fintype.card H := by
    apply (mul_le_mul_iff_right₀ hk).mp
    calc
      K*(2*bad.card) ≤ K*(2*(n*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = n*(2*K*w) := by ring
      _ ≤ n*n := Nat.mul_le_mul_left _ hkw
      _ ≤ K*Fintype.card H := by simpa [sq] using hd
  have hg : Fintype.card H ≤ 2*good.card := by omega
  have hn0 : 0 < n := by omega
  have hH0 : 0 < Fintype.card H := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd; omega
  have hg0 : 0 < good.card := by omega
  let B := Fin 4 → Fin (d+1)
  let sig (b : B) := good.filter (fun e => tag e = b)
  have sumsig : ∑ b : B, (sig b).card = good.card := by
    exact (Finset.card_eq_sum_card_fiberwise (s := good) (t := (univ : Finset B))
        (f := tag) (by simp)).symm
  obtain ⟨b, -, hbest⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset B))
    (f := fun _ => good.card) (g := fun b => (d+1)^4 * (sig b).card) univ_nonempty (by
      rw [← Finset.mul_sum,sumsig]
      simp [B])
  have hspos : 0 < (sig b).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.mul_zero] at hbest
    exact Nat.not_lt_of_ge hbest hg0
  obtain ⟨e,he⟩ := Finset.card_pos.mp hspos
  have heb := mem_filter.mp he
  have hsb : StrictMono b := heb.2 ▸ (mem_filter.mp heb.1).2
  refine ⟨sig b,b,hsb,?_,?_,?_⟩
  · simpa only [Nat.mul_assoc,d] using hg.trans (Nat.mul_le_mul_left 2 hbest)
  · intro x hx t
    exact congrArg Fin.val (congrFun (mem_filter.mp hx).2 t)
  · intro x hx y hy t s hts
    have h1 := congrFun (mem_filter.mp hx).2 t
    have h2 := congrFun (mem_filter.mp hy).2 s
    exact hbinMono.reflect_lt (show bin (q x t) < bin (q y s) from h1.trans_lt ((hsb hts).trans_eq h2.symm))

/-- Vertex-set form of the separated-interval lemma. -/
theorem separatedFourClasses {V H : Type*} [Fintype V] [Fintype H]
    {K : ℕ} (hk : 0 < K) (hn : 4*K ≤ Fintype.card V) (x : V → ℝ)
    (hx : Function.Injective x) (pkt : H → Finset V) (h4 : ∀ e, (pkt e).card = 4)
    (hlin : ∀ {e f a b}, a ∈ pkt e → b ∈ pkt e → a ∈ pkt f → b ∈ pkt f → a ≠ b → e = f)
    (hd : (Fintype.card V)^2 ≤ K * Fintype.card H) :
    ∃ (F : Finset H) (A : Fin 4 → Finset V),
      Fintype.card H ≤ (2 * (4*K+1)^4) * F.card ∧
      (∀ i j : Fin 4, i < j → ∀ a ∈ A i, ∀ b ∈ A j, x a < x b) ∧
      (∀ e ∈ F, ∀ i, ∃ v ∈ A i, v ∈ pkt e) := by
  classical
  let X := (univ : Finset V).image x
  have hX : X.card = Fintype.card V := by simp [X, card_image_of_injective _ hx]
  let rx (v : V) : X := ⟨x v, mem_image_of_mem _ (mem_univ _)⟩
  let r : V ↪ Fin (Fintype.card V) := ⟨fun v => (X.orderIsoOfFin hX).symm (rx v), by
    intro a b h
    exact hx (congrArg Subtype.val ((X.orderIsoOfFin hX).symm.injective h))⟩
  let t (e : H) := (pkt e).map r
  have ht (e : H) : (t e).card = 4 := by simpa [t] using h4 e
  let q (e : H) (i : Fin 4) := ((t e).orderIsoOfFin (ht e) i).val
  have hq (e : H) : StrictMono (q e) := ((t e).orderIsoOfFin (ht e)).strictMono
  have hqt (e : H) (i : Fin 4) : ∃ v ∈ pkt e, r v = q e i :=
    mem_map.mp (((t e).orderIsoOfFin (ht e) i).prop)
  choose v hv hvq using hqt
  have hpair {e f : H} {i j k l : Fin 4} (hij : i < j) (_ : k < l)
      (h1 : q e i = q f k) (h2 : q e j = q f l) : e = f := by
    have he1 : v e i = v f k := r.injective ((hvq e i).trans (h1.trans (hvq f k).symm))
    have he2 : v e j = v f l := r.injective ((hvq e j).trans (h2.trans (hvq f l).symm))
    apply hlin (hv e i) (hv e j) (he1.symm ▸ hv f k) (he2.symm ▸ hv f l)
    intro he
    exact (hq e hij).ne ((hvq e i).symm.trans ((congrArg r he).trans (hvq e j)))
  obtain ⟨F, _, _, hF, -, hsep⟩ := rankSeparatedOfDense hk hn q hq (fun h1 h2 => hpair h1 h2) hd
  let A (i : Fin 4) := F.image (fun e => v e i)
  refine ⟨F, A, hF, ?_, ?_⟩
  · intro i j hij a ha b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    have hr : r (v e i) < r (v f j) := by rw [hvq,hvq]; exact hsep e he f hf i j hij
    exact (X.orderIsoOfFin hX).symm.lt_iff_lt.mp hr
  · intro e he i
    exact ⟨v e i, mem_image_of_mem _ he, hv e i⟩

end OrderedSectors

open EuclideanGeometry Finset

/-- Choose a real linear coordinate having no ties. -/
theorem projection_inj_on_finite (S : Set ℝ²) (hs : S.Finite) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ² => p 0 + t * p 1) S := by
  classical
  let C := (S ×ˢ S).image (fun z : ℝ² × ℝ² => (z.2 0 - z.1 0) / (z.1 1 - z.2 1))
  have hC : C.Finite := (hs.prod hs).image _
  obtain ⟨t,ht⟩ := hC.exists_notMem
  refine ⟨t, ?_⟩
  intro p hp q hq h
  have hnot : t ≠ (q 0-p 0)/(p 1-q 1) := by
    intro he
    exact ht ⟨(p,q), ⟨hp,hq⟩, he.symm⟩
  have h1 : p 1 = q 1 := by
    by_contra nz
    exact hnot ((eq_div_iff (sub_ne_zero_of_ne nz)).2 (by linarith))
  have h0 : p 0 = q 0 := by simpa [h1] using h
  ext i; fin_cases i <;> assumption

/-- Extraction of a positive fraction of the four-lines in four ordered,
geometrically separated real coordinate sectors. -/
theorem many_lines_in_separated_sectors (S : Set ℝ²) (hS : S.Finite)
    {K : ℕ} (hk : 0 < K) (hn : 4*K ≤ S.ncard)
    (hd : S.ncard^2 ≤ K * (linesWithPointsFor 4 S).ncard) :
    ∃ t : ℝ, ∃ (A : Fin 4 → Set ℝ²) (E : Set (AffineSubspace ℝ ℝ²)),
      (∀ i, A i ⊆ S) ∧ E ⊆ linesWithPointsFor 4 S ∧
      (linesWithPointsFor 4 S).ncard ≤ (2 * (4*K+1)^4) * E.ncard ∧
      (∀ i j : Fin 4, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p 0+t*p 1 < q 0+t*q 1) ∧
      (∀ L ∈ E, ∀ i, (↑L ∩ A i).Nonempty) := by
  classical
  obtain ⟨t,ht⟩ := projection_inj_on_finite S hS
  let H := linesWithPointsFor 4 S
  have finH : H.Finite := by
    let g : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun z => line[ℝ, z.1,z.2]
    apply ((hS.prod hS).image g).subset
    rintro L ⟨⟨a,ha,b,hb,-,rfl⟩,_⟩
    exact ⟨(a,b),⟨ha,hb⟩,rfl⟩
  let _ := hS.fintype
  let _ := finH.fintype
  have hs' : Fintype.card S = S.ncard := Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)
  have hH' : Fintype.card H = H.ncard := Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)
  let g (L : H) : Finset S := univ.filter fun p => p.val ∈ L.val
  have hg {L : H} {p : S} : p ∈ g L ↔ p.val ∈ L.val := by simp [g]
  have h4 (L : H) : (g L).card = 4 := by
    let u : S ↪ ℝ² := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : ((g L).map u : Set ℝ²) = (↑L.val ∩ S) := by
      ext p
      simp only [Finset.mem_map, Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨q,hq,rfl⟩; exact ⟨hg.mp hq,q.2⟩
      · rintro ⟨hp,hs⟩; exact ⟨⟨p,hs⟩,hg.mpr hp,rfl⟩
    simpa [← heq] using L.prop.2
  have lineEq {L : H} {p q : S} (hp : p ∈ g L) (hq : q ∈ g L) (hne : p ≠ q) :
      line[ℝ, p.val,q.val] = L.val := by
    obtain ⟨⟨a,_,b,_,hab,heq⟩,_⟩ := L.prop
    rw [← heq]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (heq.symm ▸ hg.mp hp) (heq.symm ▸ hg.mp hq)
      (fun ho => hne (Subtype.ext ho))
  obtain ⟨F,A,hF,hsep,hinc⟩ := OrderedSectors.separatedFourClasses hk (hn.trans_eq hs'.symm)
    (fun p : S => p.val 0+t*p.val 1) (fun a b h => Subtype.ext (ht a.prop b.prop h))
    g h4 (fun hp hq hp' hq' hne => Subtype.ext ((lineEq hp hq hne).symm.trans (lineEq hp' hq' hne)))
    (by simpa only [hs',hH',H] using hd)
  let toSet (i : Fin 4) : Set ℝ² := Subtype.val '' ((A i : Finset S) : Set S)
  let E : Set (AffineSubspace ℝ ℝ²) := Subtype.val '' (F : Set H)
  have hcE : E.ncard = F.card := by
    have he : E = ((F.image Subtype.val) : Set (AffineSubspace ℝ ℝ²)) := by simp [E]
    rw [he,Set.ncard_coe_finset,Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨t,toSet,E,?_,?_,?_,?_,?_⟩
  · rintro i _ ⟨p,hp,rfl⟩; exact p.prop
  · rintro _ ⟨L,hL,rfl⟩; exact L.prop
  · simpa only [H,hcE,← hH'] using hF
  · rintro i j hij _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact hsep i j hij p hp q hq
  · rintro _ ⟨L,hL,rfl⟩ i
    obtain ⟨v,hv,hg'⟩ := hinc L hL i
    exact ⟨v.val, hg.mp hg', v,hv,rfl⟩


/-- Scale-quantified failure of the exact displayed little-o statement. -/
theorem webs_of_failure (bad : ¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
    (fun n => (n : ℝ)^2)) :
    ∃ K : ℕ, 0<K ∧ ∀ B : ℕ, ∃ W : ShearedWeb12.Web, B ≤ W.S.card ∧ W.S.card^2 ≤ K*W.M.card := by
  apply ShearedWeb12.counter_web (linesWithPointsFor 4) many_lines_in_separated_sectors ?_
    fourMax_isLittleO_of_uniform bad
  rintro S L ⟨⟨u,hu,v,hv,_,rfl⟩,_⟩; exact ⟨u,hu,v,hv,rfl⟩

/-- The direct ordinal-rerooting producer: a sequence of actual finite webs, one fixed
inverse density bound, and side `3*card(S)` diverging along the whole sequence. -/
theorem sequence_of_failure (bad : ¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
    (fun n => (n : ℝ)^2)) :
    ∃ (K:ℕ) (W:ℕ→ShearedWeb12.Web), 0<K ∧ (∀ i,i+1 ≤ (W i).S.card) ∧
      (∀ i,(W i).S.card^2 ≤ K*(W i).M.card) ∧
      Tendsto (fun i => 3*(W i).S.card) atTop atTop := by
  obtain ⟨K,hK,h⟩ := webs_of_failure bad
  choose W hW hhot using fun i:ℕ => h (i+1)
  refine ⟨K,W,hK,hW,hhot,tendsto_atTop_mono (fun i => ?_) tendsto_id⟩
  have := hW i; change i ≤ 3*(W i).S.card; omega

/-- Once the post-ordinal argument excludes such actual growing webs, this can be applied
directly to the conjecture as printed in Spec (no retagging or statement change). -/
theorem goal_of_no_sequence (excluded : ∀ (K:ℕ) (W:ℕ→ShearedWeb12.Web), 0<K →
    (∀ i,i+1 ≤ (W i).S.card) → (∀ i,(W i).S.card^2 ≤ K*(W i).M.card) →
    Tendsto (fun i => 3*(W i).S.card) atTop atTop → False) :
    (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  by_contra h
  obtain ⟨K,W,hk,h₁,h₂,h₃⟩ := sequence_of_failure h
  exact excluded K W hk h₁ h₂ h₃
end Erdos101.SpecBoundary14
#print axioms Erdos101.SpecBoundary14.webs_of_failure
#print axioms Erdos101.SpecBoundary14.sequence_of_failure
#print axioms Erdos101.SpecBoundary14.goal_of_no_sequence
