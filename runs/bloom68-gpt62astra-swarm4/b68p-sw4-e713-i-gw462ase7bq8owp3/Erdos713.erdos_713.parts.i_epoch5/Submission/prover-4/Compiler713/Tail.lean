import Submission.Compiler713.Pool

/-! # Finite polynomial high-codegree tail on robust pairs
A balanced choice of fixed-size hub tuples in a dense pair graph converts the
common-pool obstruction into a quantitative multiscale estimate. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A b-fold balanced cover by sets on each of which energy is at most C times
cardinality bounds the energy of their union (Cauchy--Schwarz along labels). -/
theorem balanced_energy {K : Type*} [Fintype K] [DecidableEq K] (U : Finset V) (sel : V → Finset K)
    {b C : ℕ} (hb : 0<b) (hs : ∀ p∈U, (sel p).card=b)
    (hc : ∀ s : K, energy G (U.filter fun p => s∈sel p) ≤ C*(U.filter fun p => s∈sel p).card) :
    b*energy G U ≤ Fintype.card K * C * U.card := by
  classical
  let P (s : K) := U.filter (fun p => s∈sel p)
  have count (Y : Finset V) (hY : Y⊆U) : (∑ s : K, (Y.filter fun p => s∈sel p).card) = b*Y.card := by
    rw [sum_counts_flip]
    calc
      _ = ∑ _p ∈ Y, b := sum_congr rfl (fun p hp => by simpa using hs p (hY hp))
      _ = _ := by simp [Nat.mul_comm]
  have localc (l) : ∑ s : K, (inSet G (P s) l).card = b*(inSet G U l).card := by
    convert count (inSet G U l) inter_subset_left using 2 with s
    congr 1
    ext p; simp [P,and_assoc,and_left_comm,and_comm]
  have cauchy (l) : (b*(inSet G U l).card)^2 ≤ Fintype.card K * ∑ s, (inSet G (P s) l).card^2 := by
    rw [←localc l]
    simpa only [card_univ,Nat.cast_id] using
      (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun s : K => (inSet G (P s) l).card))
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    b * (b*energy G U) = ∑ l, (b*(inSet G U l).card)^2 := by simp only [mul_pow, ←mul_sum]; ring
    _ ≤ ∑ l, Fintype.card K * ∑ s, (inSet G (P s) l).card^2 := sum_le_sum fun l _ => cauchy l
    _ = Fintype.card K * ∑ s, energy G (P s) := by rw [←mul_sum, sum_comm]
    _ ≤ Fintype.card K * ∑ s, C*(P s).card := Nat.mul_le_mul_left _ (sum_le_sum fun s _ => hc s)
    _ = b * (Fintype.card K*C*U.card) := by rw [←mul_sum,show ∑ s, (P s).card=b*U.card from count U Subset.rfl]; ring

/-- Sum over an arbitrary pair relation of the multiplicity of its wedges.
Includes the diagonal iff the supplied relation does. -/
def pairSet (r : V → V → Prop) [DecidableRel r] (U W : Finset V) :=
  (U ×ˢ W).filter (fun xy => r xy.1 xy.2)

private theorem filter_both (l) (U W : Finset V) :
    (U ×ˢ W).filter (fun (p : V×V) => G.Adj p.1 l ∧ G.Adj p.2 l) = inSet G U l ×ˢ inSet G W l := by
  ext ⟨x,y⟩; simp [G.adj_comm x l,G.adj_comm y l,and_assoc,and_left_comm]

theorem pair_wedge (r : V → V → Prop) [DecidableRel r] (U : Finset V) :
    (∑ p ∈ pairSet r U U, (common G p.1 p.2).card) = ∑ l : V, (pairSet r (inSet G U l) (inSet G U l)).card := by
  let T := pairSet r U U
  let f (p : V×V) (l : V) := G.Adj p.1 l ∧ G.Adj p.2 l
  have h1 (p : V×V) : common G p.1 p.2 = univ.filter (f p) := by ext l; simp [f]
  simp only [h1]
  rw [sum_counts_flip]
  exact sum_congr rfl fun l _ => congrArg card (by ext ⟨x,y⟩; simp [pairSet,f,G.adj_comm x l,G.adj_comm y l,and_assoc,and_left_comm,and_comm])

theorem rich_pair_energy {r : V → V → Prop} [DecidableRel r] {R : ℕ}
    (hr : ∀ {x y}, r x y → R≤(common G x y).card) (U : Finset V) :
    R*(pairSet r U U).card ≤ energy G U := by
  calc
    R*(pairSet r U U).card = ∑ _p∈pairSet r U U,R := by simp [Nat.mul_comm]
    _ ≤ ∑ p∈pairSet r U U, (common G p.1 p.2).card := sum_le_sum fun _ hp => hr (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [pair_wedge]; apply sum_le_sum; intro l _
      exact (card_filter_le ..).trans_eq (by rw [card_product, pow_two])

omit [Fintype V] [DecidableEq V] in
theorem pair_count {r : V → V → Prop} [DecidableRel r] (U W : Finset V) :
    (pairSet r U W).card = ∑ p∈U,(W.filter (r p)).card := by
  simp only [pairSet, card_filter, sum_product]

omit [Fintype V] [DecidableEq V] in
private theorem pair_symm {r : V → V → Prop} [DecidableRel r] (sym : ∀ {a b}, r a b → r b a)
    (U W : Finset V) : (pairSet r U W).card = (pairSet r W U).card := by
  rw [pair_count, pair_count, sum_counts_flip]
  exact sum_congr rfl fun w _ => congrArg card (by ext z; simp [show r z w ↔ r w z from ⟨sym,sym⟩])

omit [Fintype V] in
/-- Discard the labels with <k original neighbors. At most `2 k |Y|`
ordered pairs are lost; no iterative minimum-degree peeling. -/
private theorem trim_low {r : V → V → Prop} [DecidableRel r] (sym : ∀ {a b}, r a b → r b a)
    (Y : Finset V) (k : ℕ) (U := Y.filter fun p => k≤(Y.filter (r p)).card)
    (hU : U=Y.filter (fun p => k≤(Y.filter (r p)).card) := by rfl) :
    (pairSet r Y Y).card ≤ (pairSet r U U).card + 2*k*Y.card := by
  subst U
  let W := Y.filter (fun p => k≤(Y.filter (r p)).card)
  let L := Y \ W
  have hW : W ⊆ Y := filter_subset ..
  have hu : L∪W=Y := sdiff_union_of_subset hW
  have hdis : Disjoint L W := sdiff_disjoint
  have split (S : Finset V) : (pairSet r Y S).card = (pairSet r L S).card + (pairSet r W S).card := by
    simp only [pair_count]; rw [←hu, sum_union hdis]
  have bound (S : Finset V) (hS : S⊆Y) : (pairSet r L S).card ≤ k*Y.card := by
    rw [pair_count]
    calc
      _ ≤ ∑ _p∈L,k := sum_le_sum fun p hp => by
        have hn := mem_filter.not.1 (mem_sdiff.mp hp).2
        have hb : (Y.filter (r p)).card < k := lt_of_not_ge (fun hh => hn ⟨(mem_sdiff.mp hp).1,hh⟩)
        exact (card_le_card (filter_subset_filter _ hS)).trans hb.le
      _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right k (card_le_card (sdiff_subset : L⊆Y))
  have e1 := split Y
  have e2 := split W
  have sw := pair_symm (r:=r) (fun h => sym h) W Y
  have b1 := bound Y Subset.rfl
  have b2 := bound W hW
  change _ ≤ (pairSet r W W).card+_
  nlinarith

omit [Fintype V] in
/-- Pick the same number `b=(y/M+1)^7` of distinct *injective* hub tuples
at every vertex above the local robust-degree threshold. -/
private theorem select_hubs (Y : Finset V) {r : V → V → Prop} [DecidableRel r] (M : ℕ)
    (p : V) (hp : Y.card/M + 7 ≤ (Y.filter (r p)).card) :
    ∃ A : Finset (Bare.Point ↪ Y), A.card=(Y.card/M+1)^7 ∧ ∀ s∈A,∀ i, r p (s i).val := by
  classical
  let N := Y.filter (r p)
  let b := (Y.card/M+1)^7
  have nb : b ≤ Fintype.card (Bare.Point ↪ N) := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, show Fintype.card Bare.Point=7 by decide]
    exact (Nat.pow_le_pow_left (by change _≤N.card at hp; omega) 7).trans
      (Nat.pow_sub_le_descFactorial ..)
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s:=(univ : Finset (Bare.Point ↪ N))) (by simpa using nb)
  let incl : N ↪ Y := ⟨fun i => ⟨i.val,(mem_filter.mp i.property).1⟩, fun _ _ h => Subtype.ext (congrArg (fun z : Y => z.val) h)⟩
  let f (s : Bare.Point ↪ N) := s.trans incl
  have fi : Function.Injective f := fun i j h => DFunLike.ext _ _ (fun z => incl.injective (DFunLike.congr_fun h z))
  exact ⟨S.image f,(card_image_of_injective _ fi).trans hS,fun s hs i => by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp (w i).property).2⟩

namespace Bare

/-- A local, purely integer version of the polynomial tail. The relation can
be *any symmetric subrelation* of the robust high pairs; useful after deletions. -/
theorem local_robust_tail (free : S.Free G) {Δ M R : ℕ} (hΔ : ∀ v, G.degree v≤Δ)
    (hM : 0<M) (hR : 640*M^8≤R) (Y : Finset V) (hY : Y.card≤Δ)
    (r : V → V → Prop) [DecidableRel r] (sym : ∀ {a b}, r a b → r b a)
    (hr : ∀ {x y}, r x y → R≤(common G x y).card ∧ Robust G 57 K₀ x y) :
    M*(pairSet r Y Y).card ≤ (3*Δ+14*M)*Y.card := by
  classical
  let k := Y.card/M+7
  let b := (Y.card/M+1)^7
  let U := Y.filter fun p => k≤(Y.filter (r p)).card
  let K := Point ↪ Y
  have caseU (p : V) : ∃ A : Finset K, (p∈U → A.card=b) ∧ ∀ s∈A, ∀ i, r p (s i).val := by
    by_cases h : p∈U
    · obtain ⟨A,hb,hs⟩ := select_hubs Y M p ((mem_filter.mp h).2)
      exact ⟨A,fun _ => hb,hs⟩
    · exact ⟨∅,by simp [h], by simp⟩
  choose sel hs hsel using caseU
  have hu : U.card ≤ Y.card := card_filter_le ..
  have hb : 0<b := by dsimp [b]; positivity
  have hcov (s : K) : energy G (U.filter fun p => s∈sel p) ≤ 640*Δ*(U.filter fun p => s∈sel p).card := by
    let P := U.filter fun p => s∈sel p
    have hp : P.card ≤ Δ := (card_filter_le ..).trans (hu.trans hY)
    apply (energy_cap G free hΔ (s.trans (Function.Embedding.subtype _)) P ?_).trans
    · change 320 * P.card * (P.card+Δ) ≤ 640*Δ*P.card
      nlinarith [Nat.mul_le_mul_left P.card hp]
    · exact fun i p h => (hr (sym (hsel p s (mem_filter.mp h).2 i))).2
  have hcov' := balanced_energy G U sel (C:=640*Δ) hb hs hcov
  have rk := rich_pair_energy G (r:=r) (fun h => (hr h).1) U
  have hKs : Fintype.card K ≤ Y.card^7 := by
    change Fintype.card (Point ↪ Y) ≤ _
    simpa [show Fintype.card Point=7 by decide] using
      Fintype.card_le_of_injective (fun (s : Point ↪ Y) => (s : Point → Y)) DFunLike.coe_injective
  have hK : Fintype.card K ≤ M^7*b := hKs.trans (by
    simpa [b,mul_pow] using Nat.pow_le_pow_left (Nat.lt_mul_div_succ Y.card hM).le 7)
  have e : (640*M^8)*(pairSet r U U).card ≤ 640*M^7*Δ*Y.card := by
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      b * (640*M^8*(pairSet r U U).card) ≤ b*(R*(pairSet r U U).card) := by gcongr
      _ ≤ b*energy G U := Nat.mul_le_mul_left _ rk
      _ ≤ Fintype.card K*(640*Δ)*U.card := hcov'
      _ ≤ (M^7*b)*(640*Δ)*Y.card := by gcongr
      _ = _ := by ring
  have e' : M*(pairSet r U U).card ≤ Δ*Y.card := Nat.le_of_mul_le_mul_left
    (c:=640*M^7) (by convert e using 1 <;> ring) (by positivity)
  have lt := trim_low (r:=r) (fun h => sym h) Y k
  have divle := Nat.div_mul_le_self Y.card M
  calc
    _ ≤ M*((pairSet r U U).card + 2*k*Y.card) := Nat.mul_le_mul_left _ lt
    _ ≤ _ := by
      dsimp [k]; nlinarith [Nat.mul_le_mul_right Y.card divle,Nat.mul_le_mul_right Y.card hY]

/-- Global finite robust wedge tail, even in an irregular S-free graph. -/
theorem robust_tail (free : S.Free G) {Δ M R : ℕ} (hΔ : ∀ v, G.degree v≤Δ)
    (hM : 0<M) (hR : 640*M^8≤R) (r : V → V → Prop) [DecidableRel r]
    (sym : ∀ {a b}, r a b → r b a)
    (hr : ∀ {x y}, r x y → R≤(common G x y).card ∧ Robust G 57 K₀ x y) :
    M*(∑ p∈pairSet r univ univ, (common G p.1 p.2).card) ≤ (3*Δ+14*M)*(∑ v, G.degree v) := by
  classical
  rw [pair_wedge,mul_sum,mul_sum]
  apply sum_le_sum
  intro l _
  simpa using local_robust_tail G free hΔ hM hR (G.neighborFinset l)
    (by simpa using hΔ l) r (fun h => sym h) (fun h => hr h)

end Bare
end Compiler713
