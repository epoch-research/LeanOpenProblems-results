import Submission.RoundLimits

/-! # Local uniqueness of a reliable four-chunk

Two different proposed four-classes through `v` give at least five witnesses
for every pair in the intersection of their good neighborhoods. This allows
us to round directly on flags, without a bound on the degree of a partner graph.
-/
namespace E713.Round
open Finset SimpleGraph Capture Normalize Filter Topology
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- High-codegree paths through this particular middle. -/
def heavy (G : SimpleGraph V) (v : V) : ℕ :=
  ((N G v ×ˢ N G v).filter fun a => 4 < cg G a.1 a.2).card

lemma heavy_sum (G : SimpleGraph V) : ∑ v, (heavy G v : ℝ) = tailMass G 4 := by
  rw [← tail_paths,pathSum_mid]
  simp only [heavy,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_product]

def Fit (G : SimpleGraph V) (v : V) : Prop :=
  rt V ≤ (G.degree v : ℝ) ∧ 4*(heavy G v : ℝ) < Fintype.card V

def Reliable {G : SimpleGraph V} (L : Layout G) (u v : V) : Prop :=
  Fit G v ∧ (L.chunk u v).card = 4 ∧ 4*((misses L u v).card : ℝ) ≤ rt V

def rejected {G : SimpleGraph V} (L : Layout G) : Finset (V × V) :=
  (arcs G).filter fun a => ¬ Reliable L a.1 a.2

/-- Each non-typical vertex pays for itself, either from the variance or
from the paths with codegree greater than four through it. -/
private lemma fit_cost (G : SimpleGraph V) {D : ℝ} (hD : 0 ≤ D) (trim : DegTrim D G) (v : V) :
    (G.degree v : ℝ)*(if ¬ Fit G v then rt V else 0) ≤
      D * (((G.degree v : ℝ) - 2 * rt V)^2 + 4 * (heavy G v : ℝ)) := by
  have sn := Real.sqrt_nonneg (Fintype.card V : ℝ)
  have ss := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  change (rt V)^2 = _ at ss
  by_cases ok : Fit G v
  · rw [if_neg (not_not.mpr ok),mul_zero]; positivity
  rw [if_pos ok]
  calc (G.degree v : ℝ)*rt V ≤ (D*rt V)*rt V := mul_le_mul_of_nonneg_right (trim v) sn
       _ = D*(Fintype.card V : ℝ) := by rw [mul_assoc, ← sq, ss]
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_left _ hD
         by_cases low : rt V ≤ (G.degree v : ℝ)
         · have high := le_of_not_gt fun h => ok ⟨low,h⟩
           linarith only [high,sq_nonneg ((G.degree v : ℝ) - 2 * rt V)]
         · have h : (rt V)^2 ≤ (2*rt V - G.degree v)^2 :=
             sq_le_sq' (by linarith only [sn, le_of_not_ge low]) (by linarith only [le_of_not_ge low])
           nlinarith only [h,ss,Nat.cast_nonneg (α := ℝ) (heavy G v)]

/-- Fixed thresholds suffice: later we drop an entire chunk if any one of
its flags fails, which multiplies the loss by only a constant. -/
theorem rejected_le {G : SimpleGraph V} (L : Layout G) {D : ℝ} (hD : 0 ≤ D) (trim : DegTrim D G) :
    rt V * ((rejected L).card : ℝ) ≤ rt V * ((offSize L).card : ℝ) +
      D * (variance G + 4 * tailMass G 4) + 4 * ((nonFour G : ℝ) + layoutErr L) := by
  let s := rt V
  let f (v : V) : ℝ := if ¬ Fit G v then s else 0
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have pay (a : V × V) :
      s*(if ¬ Reliable L a.1 a.2 then (1:ℝ) else 0) ≤
      s*(if (L.chunk a.1 a.2).card ≠ 4 ∨ (L.chunk a.2 a.1).card ≠ 4 then (1:ℝ) else 0) + f a.2 + 4*((misses L a.1 a.2).card : ℝ) := by
    have nn : 0 ≤ ((misses L a.1 a.2).card : ℝ) := Nat.cast_nonneg _
    dsimp only [f]; split_ifs <;> simp only [mul_zero,mul_one] <;> unfold Reliable at * <;> grind
  have total := sum_le_sum (s := arcs G) fun a _ => pay a
  simp only [sum_add_distrib, ← mul_sum, sum_boole, arcs_flip G (fun u _ => f u), arcs_src] at total
  change s * ((rejected L).card : ℝ) ≤ s * ((offSize L).card : ℝ) +
    ∑ v, (G.degree v : ℝ)*f v + 4 * ∑ a ∈ arcs G, ((misses L a.1 a.2).card : ℝ) at total
  have cost := sum_le_sum (s := univ) fun v _ => fit_cost G hD trim v
  simp only [← mul_sum,sum_add_distrib,heavy_sum] at cost
  change (∑ v, (G.degree v : ℝ)*f v) ≤ D*(variance G + 4 * tailMass G 4) at cost
  change s * _ ≤ s * _ + _ + _
  linarith only [total,cost,misses_total L]

theorem rejected_limit {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (L : ∀ i, Layout (G i))
    {D : ℝ} (hD : 0 ≤ D) (trim : ∀ i, DegTrim D (G i))
    (j : Tendsto (fun i => ((offSize (L i)).card : ℝ)/size32 (n i)) atTop (𝓝 0))
    (t : Tendsto (fun i => (tailMass (G i) 4 : ℝ)/(n i:ℝ)^2) atTop (𝓝 0))
    (q : Tendsto (fun i => (nonFour (G i) : ℝ)/(n i:ℝ)^2) atTop (𝓝 0))
    (e : Tendsto (fun i => (layoutErr (L i) : ℝ)/(n i:ℝ)^2) atTop (𝓝 0))
    (v : Tendsto (fun i => variance (G i)/(n i:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun i => ((rejected (L i)).card : ℝ)/size32 (n i)) atTop (𝓝 0) := by
  have h := (j.add (tendsto_const_nhds.mul (v.add (tendsto_const_nhds.mul t (a := (4:ℝ)))) (a := D))).add
    (tendsto_const_nhds.mul (q.add e) (a := (4:ℝ)))
  simp only [mul_zero,add_zero] at h
  apply squeeze_zero (fun i => by positivity) _ h
  apply Eventually.of_forall; intro i
  have b := div_le_div_of_nonneg_right (rejected_le (L i) hD (trim i)) (sq_nonneg (n i:ℝ))
  simpa only [rt,Fintype.card_fin,add_div,mul_div_assoc D,mul_div_assoc (4:ℝ),flag_scale] using b

/-- Two reliable chunks at one middle agree. Otherwise at least half a
square-root neighborhood sees their entire union of at least five vertices. -/
theorem unique_chunk {G : SimpleGraph V} {L : Layout G} {u t v : V}
    (h : Reliable L u v) (h' : Reliable L t v) : L.chunk u v = L.chunk t v := by
  by_contra ne
  let A := L.chunk u v ∪ L.chunk t v
  have five : 4 < A.card := by
    by_contra! b
    have e : L.chunk u v = A := eq_of_subset_of_card_le subset_union_left (h.2.1 ▸ b)
    have e' : L.chunk t v = A := eq_of_subset_of_card_le subset_union_right (h'.2.1 ▸ b)
    exact ne (e.trans e'.symm)
  let K := N G v \ (misses L u v ∪ misses L t v)
  have sees (x : V) (hx : x ∈ K) : A ⊆ N G x := by
    obtain ⟨hx,ok⟩ := mem_sdiff.mp hx
    exact union_subset (sees_chunk h.2.1 hx (fun hx => ok (mem_union_left _ hx)))
      (sees_chunk h'.2.1 hx (fun hx => ok (mem_union_right _ hx)))
  have paths : K.card^2 ≤ heavy G v := by
    rw [sq, ← card_product]
    apply card_le_card
    rintro ⟨x,y⟩ hp; obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩,
      five.trans_le (card_le_card (subset_inter (sees x hx) (sees y hy)))⟩
  have card : G.degree v ≤ K.card + (misses L u v).card + (misses L t v).card := by
    have bd : (N G v).card ≤ K.card + (misses L u v ∪ misses L t v).card := card_le_card_sdiff_add_card
    change (N G v).card ≤ _; have := card_union_le (misses L u v) (misses L t v); omega
  have cr : (G.degree v : ℝ) ≤ (K.card:ℝ) + (misses L u v).card + (misses L t v).card := by exact_mod_cast card
  have s2 : rt V ≤ 2*(K.card:ℝ) := by linarith only [h.1.1,h.2.2,h'.2.2,cr]
  have sqb : (rt V)^2 ≤ (2*(K.card:ℝ))^2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr s2
  have pr : (K.card:ℝ)^2 ≤ heavy G v := by exact_mod_cast paths
  nlinarith only [sqb,pr,h.1.2,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

end
end E713.Round
