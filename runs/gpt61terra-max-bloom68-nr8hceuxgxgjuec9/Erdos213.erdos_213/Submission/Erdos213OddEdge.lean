import Submission.Erdos213FifteenEdge
import Submission.Erdos213MidlineParity

/-!
# Odd shortest edges through fifteen

Combining the focal-branch and midline parity obstructions yields 4d−1 as an
upper bound, still depending on the shortest edge.
-/
namespace Erdos213OddEdge
open EuclideanGeometry Erdos213ParityResearch Erdos213LacunaryGeometry
  Erdos213ThinStrips Erdos213ShortestEdgeBound Erdos213EightEdge
  Erdos213FifteenEdge Erdos213MidlineParity
open scoped EuclideanGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem normalized_odd_edge_bound {α : Type*} (F : Finset α)
    (x y : α → ℝ) (L : α → α → ℕ) (a b : α) (d : ℕ)
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hd : 0 < d) (hdsmall : d ≤ 15) (hd2 : 2 ≤ d) (hdodd : Odd d)
    (hax : x a=0) (hay : y a=0) (hbx : x b=d) (hby : y b=0)
    (hlen : L a b=d)
    (hsymm : ∀ u ∈ F, ∀ v ∈ F, L u v=L v u)
    (hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ L u v)
    (hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (x v-x u)^2+(y v-y u)^2)
    (hstrict : ∀ u ∈ F, ∀ v ∈ F, ∀ z ∈ F,
      u ≠ v → v ≠ z → u ≠ z → L u z < L u v+L v z) :
    F.card ≤ 3+4*(d-1) := by
  classical
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn4 : ¬ 4 ∣ d := by
    intro h
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := hdodd
    omega
  let G : Finset α := (F.erase a).erase b
  have hGsub : G ⊆ F := by
    intro u hu
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
  have hua (u : α) (hu : u ∈ G) : u ≠ a :=
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
  have hub (u : α) (hu : u ∈ G) : u ≠ b := Finset.ne_of_mem_erase hu
  let diff : α → ℤ := fun u => (L u a : ℤ)-(L u b : ℤ)
  let side : α → Bool := fun u => decide (0 ≤ y u)
  let color : α → ℤ × Bool := fun u => (diff u,side u)
  let K : Finset ℤ := Finset.Icc (1-(d : ℤ)) ((d : ℤ)-1)
  have hKcard : K.card = 2*d-1 := by
    dsimp [K]
    rw [Int.card_Icc]
    have hid : (d : ℤ)-1+1-(1-(d : ℤ)) = ((2*d-1 : ℕ) : ℤ) := by omega
    rw [hid]
    simp
  have hdiff_bounds (u : α) (hu : u ∈ G) : diff u ∈ K := by
    have huF := hGsub hu
    have h₁ := hstrict u huF b hb a ha (hub u hu) hab.symm (hua u hu)
    have h₂ := hstrict u huF a ha b hb (hua u hu) hab (hub u hu)
    rw [hsymm b hb a ha,hlen] at h₁
    rw [hlen] at h₂
    change diff u ∈ Finset.Icc (1-(d : ℤ)) ((d : ℤ)-1)
    rw [Finset.mem_Icc]
    dsimp [diff]
    omega
  let G₀ : Finset α := G.filter (fun u => diff u=0)
  let G₁ : Finset α := G.filter (fun u => diff u≠0)
  have hG₀sub : G₀ ⊆ F := (Finset.filter_subset _ _).trans hGsub
  have hG₁sub : G₁ ⊆ G := Finset.filter_subset _ _
  have hzeroX (u : α) (hu : u ∈ G₀) : x u=(d : ℝ)/2 := by
    have huF := hG₀sub hu
    have he : diff u=0 := (Finset.mem_filter.mp hu).2
    have hlenEq : L u a=L u b := by dsimp [diff] at he; omega
    have hr := hsq u huF a ha
    have hs := hsq u huF b hb
    rw [hlenEq,hax,hay] at hr
    rw [hbx,hby] at hs
    have hmul : (d : ℝ)*(2*x u-(d : ℝ))=0 := by nlinarith [hr,hs]
    have heq : 2*x u-(d : ℝ)=0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdR)
    linarith
  have hG₀card : G₀.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra huv
    have huG : u ∈ G := (Finset.mem_filter.mp hu).1
    have hvG : v ∈ G := (Finset.mem_filter.mp hv).1
    have hru2 : 4*(y u)^2=4*(L u a : ℝ)^2-(d : ℝ)^2 := by
      have hh := hsq u (hG₀sub hu) a ha
      rw [hax,hay,hzeroX u hu] at hh
      nlinarith [hh]
    have hrv2 : 4*(y v)^2=4*(L v a : ℝ)^2-(d : ℝ)^2 := by
      have hh := hsq v (hG₀sub hv) a ha
      rw [hax,hay,hzeroX v hv] at hh
      nlinarith [hh]
    have hc2 : (L u v : ℝ)^2=(y v-y u)^2 := by
      have hh := hsq u (hG₀sub hu) v (hG₀sub hv)
      rw [hzeroX u hu,hzeroX v hv] at hh
      nlinarith [hh]
    have hcpos : 0 < L u v := lt_of_lt_of_le hd
      (hmin u (hG₀sub hu) v (hG₀sub hv) huv)
    exact odd_midline_cannot_two d (L u a) (L v a) (L u v) (y u) (y v)
      hdodd hru2 hrv2 hc2 hcpos
  have hzeroK : (0 : ℤ) ∈ K := by
    change 0 ∈ Finset.Icc (1-(d : ℤ)) ((d : ℤ)-1)
    rw [Finset.mem_Icc]
    omega
  let K₁ : Finset ℤ := K.erase 0
  have hK₁card : K₁.card=2*(d-1) := by
    dsimp [K₁]
    rw [Finset.card_erase_of_mem hzeroK,hKcard]
    omega
  let Colors : Finset (ℤ × Bool) := K₁ ×ˢ Finset.univ
  have hmaps : Set.MapsTo color (↑G₁ : Set α) (↑Colors : Set (ℤ × Bool)) := by
    intro u hu
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2, ?_⟩,Finset.mem_univ _⟩
    exact hdiff_bounds u (hG₁sub hu)
  let C : ℤ × Bool → Finset α := fun p => G₁.filter (fun u => color u=p)
  have hcell (p : ℤ × Bool) (hp : p ∈ Colors) : (C p).card ≤ 1 := by
    rcases p with ⟨k,e⟩
    have hk : k ∈ K := Finset.mem_of_mem_erase (Finset.mem_product.mp hp).1
    have hk' := Finset.mem_Icc.mp hk
    have hklo : -(d : ℤ) < k := by omega
    have hkhi : k < (d : ℤ) := by omega
    have hkloR : -(d : ℝ) < (k : ℝ) := by exact_mod_cast hklo
    have hkhiR : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkhi
    let q : ℝ := (k : ℝ)/(d : ℝ)
    have hqlo : -1 < q := by dsimp [q]; apply (lt_div_iff₀ hdR).2; linarith
    have hqhi : q < 1 := by dsimp [q]; apply (div_lt_iff₀ hdR).2; linarith
    have hqprod : 0 < (1-q)*(1+q) := mul_pos (by linarith) (by linarith)
    have hq2 : q^2 < 1 := by nlinarith [hqprod]
    let beta : ℝ := Real.sqrt (1-q^2)
    have hbpos : 0 < beta := Real.sqrt_pos.2 (by linarith)
    have hunit : q^2+beta^2=1 := by
      dsimp [beta]
      rw [Real.sq_sqrt (by linarith : 0 ≤ 1-q^2)]
      ring
    let sigma : ℝ := if e then 1 else -1
    have hsig : sigma^2=1 := by cases e <;> norm_num [sigma]
    have hmemG (u : α) (hu : u ∈ C (k,e)) : u ∈ G :=
      hG₁sub (Finset.mem_filter.mp hu).1
    have hsub (u : α) (hu : u ∈ C (k,e)) : u ∈ F := hGsub (hmemG u hu)
    have hkey (u : α) (hu : u ∈ C (k,e)) : diff u=k :=
      congrArg Prod.fst (Finset.mem_filter.mp hu).2
    have hside (u : α) (hu : u ∈ C (k,e)) : side u=e :=
      congrArg Prod.snd (Finset.mem_filter.mp hu).2
    have hdsmallR : (d : ℝ) ≤ 15 := by exact_mod_cast hdsmall
    apply fifteen_focal_branch_card_le_one (C (k,e)) x y
      (fun u => L u a) (fun u => L u b) L (d : ℝ) q beta sigma d
      rfl (by exact_mod_cast hd2) hdsmallR hn4 hbpos hunit hsig
    · intro u hu
      have hh := hsq u (hsub u hu) a ha
      rw [hax,hay] at hh
      nlinarith [hh]
    · intro u hu
      have hh := hsq u (hsub u hu) b hb
      rw [hbx,hby] at hh
      nlinarith [hh]
    · intro u hu
      have hkR : (L u a : ℝ)-(L u b : ℝ) = (k : ℝ) := by
        have hh := hkey u hu
        dsimp [diff] at hh
        exact_mod_cast hh
      rw [hkR]
      dsimp [q]
      field_simp
    · intro u hu
      have hh := hside u hu
      cases e with
      | false =>
        have hy : y u < 0 := by
          have hn : ¬ 0 ≤ y u := by
            intro hhpos
            simp [side,hhpos] at hh
          linarith
        simp [sigma,abs_of_neg hy]
      | true =>
        have hy : 0 ≤ y u := by
          by_contra hn
          simp [side,hn] at hh
        simp [sigma,abs_of_nonneg hy]
    · intro u hu
      have huG := hmemG u hu
      have hnz : diff u ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hne : L u a ≠ L u b := by
        intro he
        apply hnz
        dsimp [diff]
        rw [he]
        omega
      have hmr : d ≤ L u a := hmin u (hsub u hu) a ha (hua u huG)
      have hms : d ≤ L u b := hmin u (hsub u hu) b hb (hub u huG)
      have hnat : 2*d+1 ≤ L u a+L u b := by omega
      have hreal : 2*(d : ℝ)+1 ≤ (L u a : ℝ)+L u b := by exact_mod_cast hnat
      linarith only [hreal]
    · intro u hu
      have huG := hmemG u hu
      have hh := hstrict a ha u (hsub u hu) b hb (hua u huG).symm (hub u huG) hab
      rw [hlen,hsymm a ha u (hsub u hu)] at hh
      have hn : d ≤ L u a+L u b := le_of_lt hh
      exact_mod_cast hn
    · intro u hu v hv
      exact hsq u (hsub u hu) v (hsub v hv)
    · intro u hu v hv huv
      have huG := hmemG u hu
      have hvG := hmemG v hv
      have hh := hstrict a ha u (hsub u hu) v (hsub v hv)
        (hua u huG).symm huv (hua v hvG).symm
      rw [hsymm a ha v (hsub v hv),hsymm a ha u (hsub u hu)] at hh
      exact hh
  have hsum : G₁.card = ∑ p ∈ Colors, (C p).card := by
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hG₁card : G₁.card ≤ 4*(d-1) := by
    rw [hsum]
    calc
      _ ≤ ∑ _p ∈ Colors, 1 := by
        apply Finset.sum_le_sum
        intro p hp
        exact hcell p hp
      _ = 4*(d-1) := by
        simp [Colors,Finset.card_product,hK₁card]
        ring
  have hpart : G₀.card+G₁.card=G.card :=
    Finset.card_filter_add_card_filter_not (fun u => diff u=0)
  have hGcard : G.card ≤ 1+4*(d-1) := by omega
  have hb' : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hFa := Finset.card_erase_of_mem ha
  have hGab := Finset.card_erase_of_mem hb'
  change G.card = (F.erase a).card-1 at hGab
  have hFone : 1 ≤ F.card := Finset.card_pos.mpr ⟨a,ha⟩
  have hGone : 1 ≤ (F.erase a).card := Finset.card_pos.mpr ⟨b,hb'⟩
  omega


/-- The normalized small-edge estimate for actual Euclidean sets. -/
theorem cardinality_le_odd_shortest_edge_aux {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (hdsmall : d ≤ 15) (hd2 : 2 ≤ d) (hdodd : Odd d) :
    S.ncard ≤ 3+4*(d-1) := by
  classical
  letI : Fintype S := hf.fintype
  let F : Finset S := Finset.univ
  let A : ℝ² := a.1
  let B : ℝ² := b.1
  have hab' : A ≠ B := fun he => hab (Subtype.ext he)
  have hBA : B ≠ A := hab'.symm
  have hd : 0 < d := by
    have hh : (0 : ℝ) < d := by rw [← hdist]; exact dist_pos.mpr hab'
    exact_mod_cast hh
  let T : ℝ² → ℝ² := Anchor213.normalize A B
  let x : S → ℝ := fun p => T p.1 0
  let y : S → ℝ := fun p => T p.1 1
  let L : S → S → ℕ := fun u v => natDist u.1 v.1
  have hax : x a=0 := by simp [x,T,A,Anchor213.normalize_A]
  have hay : y a=0 := by simp [y,T,A,Anchor213.normalize_A]
  have hbx : x b=(d : ℝ) := by
    simp only [x,T,B,Anchor213.normalize_B A B hBA,Anchor213.mkPt_x]
    simpa [A,B,dist_comm] using hdist
  have hby : y b=0 := by simp [y,T,B,Anchor213.normalize_B A B hBA]
  have hlen : L a b=d := by
    have hh := natDist_cast hint a.property b.property
    change (L a b : ℝ) = dist a.1 b.1 at hh
    rw [hdist] at hh
    exact_mod_cast hh
  have hsymm : ∀ u ∈ F, ∀ v ∈ F, L u v=L v u := by
    intro u hu v hv
    simp [L,natDist,dist_comm]
  have hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ L u v := by
    intro u hu v hv huv
    have hh := hshort u v huv
    rw [hdist,←natDist_cast hint u.property v.property] at hh
    exact_mod_cast hh
  have hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (x v-x u)^2+(y v-y u)^2 := by
    intro u hu v hv
    have hh := Anchor213.plane_dist_sq (T u.1) (T v.1)
    rw [show dist (T u.1) (T v.1)=dist u.1 v.1 from
      Anchor213.normalize_dist A B u.1 v.1 hBA] at hh
    rw [←natDist_cast hint u.property v.property] at hh
    change (L u v : ℝ)^2=(T u.1 0-T v.1 0)^2+(T u.1 1-T v.1 1)^2 at hh
    change (L u v : ℝ)^2=(T v.1 0-T u.1 0)^2+(T v.1 1-T u.1 1)^2
    nlinarith [hh]
  have hstrict : ∀ u ∈ F, ∀ v ∈ F, ∀ z ∈ F,
      u ≠ v → v ≠ z → u ≠ z → L u z < L u v+L v z := by
    intro u hu v hv z hz huv hvz huz
    have huv' : (u : ℝ²) ≠ v := fun he => huv (Subtype.ext he)
    have hvz' : (v : ℝ²) ≠ z := fun he => hvz (Subtype.ext he)
    have huz' : (u : ℝ²) ≠ z := fun he => huz (Subtype.ext he)
    have hh := strict_triangle htri u.property z.property v.property huz' huv' hvz'.symm
    rw [←natDist_cast hint u.property z.property,
      ←natDist_cast hint u.property v.property,
      ←natDist_cast hint v.property z.property] at hh
    change (L u z : ℝ) < (L u v : ℝ)+(L v z : ℝ) at hh
    exact_mod_cast hh
  have hh := normalized_odd_edge_bound F x y L a b d
    (Finset.mem_univ a) (Finset.mem_univ b) hab hd hdsmall hd2 hdodd
    hax hay hbx hby hlen hsymm hmin hsq hstrict
  simpa [F,Set.fintypeCard_eq_ncard] using hh


/-- For odd shortest d≤15 the zero-difference class also has at most one
point, and so the cardinality is at most 4d−1. -/
theorem cardinality_le_odd_shortest_edge {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (hdsmall : d ≤ 15) (hdodd : Odd d) :
    S.ncard ≤ 3+4*(d-1) := by
  by_cases hd2 : 2 ≤ d
  · exact cardinality_le_odd_shortest_edge_aux hf htri hint a b hab d hdist hshort
      hdsmall hd2 hdodd
  · exact cardinality_le_eight_shortest_edge hf htri hint a b hab d hdist hshort
      (by omega : d ≤ 8)

#print axioms normalized_odd_edge_bound
#print axioms cardinality_le_odd_shortest_edge_aux
#print axioms cardinality_le_odd_shortest_edge
end Erdos213OddEdge
