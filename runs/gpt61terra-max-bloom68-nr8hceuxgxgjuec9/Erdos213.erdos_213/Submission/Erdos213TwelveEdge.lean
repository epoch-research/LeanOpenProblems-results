import Submission.Erdos213FifteenEdge
import Submission.Erdos213TwelveArithmetic

/-!
# The focal distance twelve

The residual divisible-by-four case below fifteen is resolved using an exact
finite residue certificate, still yielding only a shortest-edge-dependent bound.
-/
namespace Erdos213TwelveEdge
open EuclideanGeometry Erdos213ParityResearch Erdos213LacunaryGeometry
  Erdos213ThinStrips Erdos213ShortestEdgeBound Erdos213EightEdge
  Erdos213FifteenEdge Erdos213TwelveArithmetic
open scoped EuclideanGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Numerical Gram equation for slack one at focal distance twelve, together
with the bounds forced by the shortest edge, is inconsistent. -/
theorem normalized_twelve_minimal_slack_impossible (r₁ s₁ r₂ s₂ c : ℕ)
    (x₁ y₁ x₂ y₂ : ℝ)
    (hr₁ : (r₁ : ℝ)^2=x₁^2+y₁^2)
    (hs₁ : (s₁ : ℝ)^2=(x₁-12)^2+y₁^2)
    (hr₂ : (r₂ : ℝ)^2=x₂^2+y₂^2)
    (hs₂ : (s₂ : ℝ)^2=(x₂-12)^2+y₂^2)
    (hc : (c : ℝ)^2=(x₂-x₁)^2+(y₂-y₁)^2)
    (hdiff : (r₁ : ℤ)-s₁=(r₂ : ℤ)-s₂)
    (hgap : (c : ℤ)=(r₂ : ℤ)-r₁+1)
    (hrmin : 12 ≤ r₁) (hsmin : 12 ≤ s₁) (hsum : r₁+s₁ < 37) : False := by
  have hGR : reducedGram ((12 : ℝ)^2) ((r₁ : ℝ)^2) ((r₂ : ℝ)^2)
      ((s₁ : ℝ)^2) ((s₂ : ℝ)^2) ((c : ℝ)^2)=0 := by
    rw [hr₁,hr₂,hs₁,hs₂,hc]
    simp only [reducedGram]
    ring
  have hGI : reducedGram ((12 : ℤ)^2) ((r₁ : ℤ)^2) ((r₂ : ℤ)^2)
      ((s₁ : ℤ)^2) ((s₂ : ℤ)^2) ((c : ℤ)^2)=0 := by
    apply Int.cast_injective (α := ℝ)
    simpa only [reducedGram,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Int.cast_zero] using hGR
  let t : ℤ := (r₂ : ℤ)-r₁
  have hr : (r₂ : ℤ)=(r₁ : ℤ)+t := by dsimp [t]; omega
  have hs : (s₂ : ℤ)=(s₁ : ℤ)+t := by dsimp [t]; omega
  have hc' : (c : ℤ)=t+1 := by simpa [t] using hgap
  rw [hr,hs,hc'] at hGI
  apply twelve_gap_one_incompatible r₁ s₁ t hrmin hsmin hsum
  simpa [focalGram] using hGI

/-- One signed nonzero focal branch has at most one point at shortest edge
12. This is its ordered numerical core. -/
theorem twelve_focal_branch_ordered (d q beta sigma x₁ y₁ x₂ y₂ : ℝ)
    (r₁ s₁ r₂ s₂ c : ℕ)
    (hcast : d=12) (hrmin : 12 ≤ r₁) (hsmin : 12 ≤ s₁) (hb : 0 < beta)
    (hunit : q^2+beta^2=1) (hsigma : sigma^2=1)
    (hr₁ : (r₁ : ℝ)^2=x₁^2+y₁^2)
    (hs₁ : (s₁ : ℝ)^2=(x₁-d)^2+y₁^2)
    (hr₂ : (r₂ : ℝ)^2=x₂^2+y₂^2)
    (hs₂ : (s₂ : ℝ)^2=(x₂-d)^2+y₂^2)
    (hdelta₁ : (r₁ : ℝ)-(s₁ : ℝ)=d*q)
    (hdelta₂ : (r₂ : ℝ)-(s₂ : ℝ)=d*q)
    (hbranch₁ : y₁=sigma*|y₁|) (hbranch₂ : y₂=sigma*|y₂|)
    (hmean₁ : d+1/2 ≤ ((r₁ : ℝ)+s₁)/2)
    (htri₁ : d ≤ (r₁ : ℝ)+s₁) (htri₂ : d ≤ (r₂ : ℝ)+s₂)
    (horder : r₁ ≤ r₂) (hstrict : r₂ < r₁+c)
    (hc : (c : ℝ)^2=(x₂-x₁)^2+(y₂-y₁)^2) : False := by
  have hdone : 2 ≤ d := by rw [hcast]; norm_num
  have hdsmall : d ≤ 15 := by rw [hcast]; norm_num
  have hd : 0 < d := by linarith
  let t₁ : ℝ := ((r₁ : ℝ)+s₁)/2
  let t₂ : ℝ := ((r₂ : ℝ)+s₂)/2
  let h₁ : ℝ := |y₁|/beta
  let h₂ : ℝ := |y₂|/beta
  obtain ⟨hx₁,hh₁⟩ := focus_ray_parameters d x₁ y₁ (r₁ : ℝ) (s₁ : ℝ)
    q beta hd hb hunit hdelta₁ hr₁ hs₁
  obtain ⟨hx₂,hh₂⟩ := focus_ray_parameters d x₂ y₂ (r₂ : ℝ) (s₂ : ℝ)
    q beta hd hb hunit hdelta₂ hr₂ hs₂
  have ht₁ : d/2 ≤ t₁ := by dsimp [t₁]; linarith
  have ht₂ : d/2 ≤ t₂ := by dsimp [t₂]; linarith
  have hh₁0 : 0 ≤ h₁ := div_nonneg (abs_nonneg _) (le_of_lt hb)
  have hh₂0 : 0 ≤ h₂ := div_nonneg (abs_nonneg _) (le_of_lt hb)
  have h₁sq : h₁^2=t₁^2-d^2/4 := by simpa [h₁,t₁] using hh₁
  have h₂sq : h₂^2=t₂^2-d^2/4 := by simpa [h₂,t₂] using hh₂
  have he₁ := hyperbola_defect d t₁ h₁ hd ht₁ hh₁0 h₁sq
  have he₂ := hyperbola_defect d t₂ h₂ hd ht₂ hh₂0 h₂sq
  have he₂pos : 0 < t₂-h₂ := by
    have hp : 0 < d^2 := sq_pos_of_pos hd
    nlinarith only [h₂sq,he₂.1,hp,hh₂0,ht₂]
  have hdprod : 0 ≤ (d-1)*(15-d) := mul_nonneg (by linarith) (by linarith)
  have hdpoly : 8 ≤ d*(16-d) := by nlinarith only [hdprod]
  have ht₁big : d+1/2 ≤ t₁ := by simpa [t₁] using hmean₁
  have ht₁minus : 0 ≤ t₁-2 := by linarith
  have hdeltaSq : (t₁-2)^2 ≤ h₁^2 := by nlinarith only [h₁sq,ht₁big,hdpoly]
  have hdeltaBound : t₁-h₁ ≤ 2 := by
    have hh := (sq_le_sq₀ ht₁minus hh₁0).1 hdeltaSq
    linarith
  have horderR : (r₁ : ℝ) ≤ r₂ := by exact_mod_cast horder
  have hdt : t₂-t₁=(r₂ : ℝ)-r₁ := by dsimp [t₁,t₂]; linarith [hdelta₁,hdelta₂]
  have htorder : t₁ ≤ t₂ := by linarith
  have ht1pos : 0 < t₁ := by linarith
  have hquad : 0 ≤ (t₂-t₁)*(t₁+t₂) := mul_nonneg (by linarith) (by linarith)
  have hhsq : h₁^2 ≤ h₂^2 := by nlinarith only [h₁sq,h₂sq,hquad]
  have hhorder : h₁ ≤ h₂ := (sq_le_sq₀ hh₁0 hh₂0).1 hhsq
  have hsum : 0 < t₁+t₂ := by linarith
  have hprod : 0 ≤ (h₂-h₁)*((t₁+t₂)-(h₁+h₂)) :=
    mul_nonneg (by linarith) (by linarith [he₁.1,he₂.1])
  have hdhmul : 0 ≤ (h₂-h₁-(t₂-t₁))*(t₁+t₂) := by
    nlinarith only [hprod,h₁sq,h₂sq]
  have hdh : t₂-t₁ ≤ h₂-h₁ := by
    by_contra hn
    have hneg : (h₂-h₁-(t₂-t₁))*(t₁+t₂) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hsum
    linarith
  have hy₁ : y₁=sigma*beta*h₁ := by
    rw [hbranch₁]
    dsimp [h₁]
    field_simp
  have hy₂ : y₂=sigma*beta*h₂ := by
    rw [hbranch₂]
    dsimp [h₂]
    field_simp
  have hdx : x₂-x₁=q*(t₂-t₁) := by
    change x₁-d/2=q*t₁ at hx₁
    change x₂-d/2=q*t₂ at hx₂
    linarith
  have hdy : y₂-y₁=sigma*beta*(h₂-h₁) := by rw [hy₁,hy₂]; ring
  have hcformula : (c : ℝ)^2=q^2*(t₂-t₁)^2+beta^2*(h₂-h₁)^2 := by
    calc
      _ = (x₂-x₁)^2+(y₂-y₁)^2 := hc
      _ = (q*(t₂-t₁))^2+(sigma*beta*(h₂-h₁))^2 := by rw [hdx,hdy]
      _ = q^2*(t₂-t₁)^2+sigma^2*beta^2*(h₂-h₁)^2 := by ring
      _ = q^2*(t₂-t₁)^2+beta^2*(h₂-h₁)^2 := by rw [hsigma]; ring
  have hsqle : (t₂-t₁)^2 ≤ (h₂-h₁)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).2 hdh
  have hqprod := mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hsqle)
  have hunitmul : (q^2+beta^2)*(h₂-h₁)^2=(h₂-h₁)^2 := by rw [hunit]; ring
  have hc2le : (c : ℝ)^2 ≤ (h₂-h₁)^2 := by nlinarith only [hcformula,hqprod,hunitmul]
  have hcle : (c : ℝ) ≤ h₂-h₁ :=
    (sq_le_sq₀ (by positivity) (by linarith)).1 hc2le
  have hgap : r₂+1 ≤ r₁+c := by omega
  have hgapR : (r₂ : ℝ)+1 ≤ (r₁ : ℝ)+c := by exact_mod_cast hgap
  have hltR : (c : ℝ)+(r₁ : ℝ) < (r₂ : ℝ)+2 := by
    linarith only [hdeltaBound,he₂pos,hcle,hdt]
  have hlt : c+r₁ < r₂+2 := by exact_mod_cast hltR
  have hgapI : (c : ℤ)=(r₂ : ℤ)-r₁+1 := by omega
  have hdiffR : (r₁ : ℝ)-(s₁ : ℝ)=(r₂ : ℝ)-(s₂ : ℝ) := by
    linarith only [hdelta₁,hdelta₂]
  have hdiffI : (r₁ : ℤ)-s₁=(r₂ : ℤ)-s₂ := by exact_mod_cast hdiffR
  have hdefect : 1 < t₁-h₁ := by
    linarith only [hgapR,hcle,hdt,he₂pos]
  have hminus : 0 ≤ t₁-1 := by linarith [hh₁0]
  have hsquare : h₁^2 < (t₁-1)^2 :=
    (sq_lt_sq₀ hh₁0 hminus).2 (by linarith)
  have heq12 : h₁^2=t₁^2-36 := by
    rw [hcast] at h₁sq
    norm_num at h₁sq
    exact h₁sq
  have hsumR : (r₁ : ℝ)+(s₁ : ℝ) < 37 := by
    have hh : 2*t₁ < 37 := by nlinarith only [heq12,hsquare]
    dsimp [t₁] at hh
    linarith
  have hsum : r₁+s₁ < 37 := by exact_mod_cast hsumR
  have hs₁' : (s₁ : ℝ)^2=(x₁-12)^2+y₁^2 := by simpa [hcast] using hs₁
  have hs₂' : (s₂ : ℝ)^2=(x₂-12)^2+y₂^2 := by simpa [hcast] using hs₂
  exact normalized_twelve_minimal_slack_impossible r₁ s₁ r₂ s₂ c x₁ y₁ x₂ y₂
    hr₁ hs₁' hr₂ hs₂' hc hdiffI hgapI hrmin hsmin hsum

/-- Finite-set form of the twelve-edge branch obstruction. -/
theorem twelve_focal_branch_card_le_one {α : Type*} (F : Finset α)
    (x y : α → ℝ) (r s : α → ℕ) (L : α → α → ℕ)
    (d q beta sigma : ℝ)
    (hcast : d=12) (hb : 0 < beta)
    (hunit : q^2+beta^2=1) (hsigma : sigma^2=1)
    (hr : ∀ u ∈ F, (r u : ℝ)^2=(x u)^2+(y u)^2)
    (hs : ∀ u ∈ F, (s u : ℝ)^2=(x u-d)^2+(y u)^2)
    (hdelta : ∀ u ∈ F, (r u : ℝ)-(s u : ℝ)=d*q)
    (hbranch : ∀ u ∈ F, y u=sigma*|y u|)
    (hminr : ∀ u ∈ F, 12 ≤ r u) (hmins : ∀ u ∈ F, 12 ≤ s u)
    (hmean : ∀ u ∈ F, d+1/2 ≤ ((r u : ℝ)+s u)/2)
    (htri : ∀ u ∈ F, d ≤ (r u : ℝ)+(s u : ℝ))
    (hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (x v-x u)^2+(y v-y u)^2)
    (hstrict : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → r v < r u+L u v) :
    F.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro u hu v hv
  by_contra huv
  rcases le_total (r u) (r v) with horder | horder
  · exact twelve_focal_branch_ordered d q beta sigma (x u) (y u) (x v) (y v)
      (r u) (s u) (r v) (s v) (L u v) hcast (hminr u hu) (hmins u hu) hb hunit hsigma
      (hr u hu) (hs u hu) (hr v hv) (hs v hv) (hdelta u hu) (hdelta v hv)
      (hbranch u hu) (hbranch v hv) (hmean u hu) (htri u hu) (htri v hv) horder
      (hstrict u hu v hv huv) (hsq u hu v hv)
  · exact twelve_focal_branch_ordered d q beta sigma (x v) (y v) (x u) (y u)
      (r v) (s v) (r u) (s u) (L v u) hcast (hminr v hv) (hmins v hv) hb hunit hsigma
      (hr v hv) (hs v hv) (hr u hu) (hs u hu) (hdelta v hv) (hdelta u hu)
      (hbranch v hv) (hbranch u hu) (hmean v hv) (htri v hv) (htri u hu) horder
      (hstrict v hv u hu (Ne.symm huv)) (hsq v hv u hu)

/-- The full focal count when the shortest edge has length twelve. -/
theorem normalized_twelve_edge_bound {α : Type*} (F : Finset α)
    (x y : α → ℝ) (L : α → α → ℕ) (a b : α) (d : ℕ)
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hd : 0 < d) (hd12 : d=12)
    (hax : x a=0) (hay : y a=0) (hbx : x b=d) (hby : y b=0)
    (hlen : L a b=d)
    (hsymm : ∀ u ∈ F, ∀ v ∈ F, L u v=L v u)
    (hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ L u v)
    (hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (x v-x u)^2+(y v-y u)^2)
    (hstrict : ∀ u ∈ F, ∀ v ∈ F, ∀ z ∈ F,
      u ≠ v → v ≠ z → u ≠ z → L u z < L u v+L v z) :
    F.card ≤ 4+4*(d-1) := by
  classical
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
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
  have hG₀card : G₀.card ≤ 2 := by
    apply strip_card_le_two G₀ y x L (d : ℝ) 0 hdR (by norm_num)
    · intro u hu v hv huv
      exact_mod_cast hmin u (hG₀sub hu) v (hG₀sub hv) huv
    · intro u hu v hv
      have hh := hsq u (hG₀sub hu) v (hG₀sub hv)
      nlinarith [hh]
    · intro u hu v hv z hz huv hvz huz
      exact hstrict u (hG₀sub hu) v (hG₀sub hv) z (hG₀sub hz) huv hvz huz
    · intro u hu v hv
      rw [hzeroX u hu,hzeroX v hv,sub_self,abs_zero]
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
    apply twelve_focal_branch_card_le_one (C (k,e)) x y
      (fun u => L u a) (fun u => L u b) L (d : ℝ) q beta sigma
      (by exact_mod_cast hd12) hbpos hunit hsig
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
      rw [←hd12]
      exact hmin u (hsub u hu) a ha (hua u huG)
    · intro u hu
      have huG := hmemG u hu
      rw [←hd12]
      exact hmin u (hsub u hu) b hb (hub u huG)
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
  have hGcard : G.card ≤ 2+4*(d-1) := by omega
  have hb' : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hFa := Finset.card_erase_of_mem ha
  have hGab := Finset.card_erase_of_mem hb'
  change G.card = (F.erase a).card-1 at hGab
  have hFone : 1 ≤ F.card := Finset.card_pos.mpr ⟨a,ha⟩
  have hGone : 1 ≤ (F.erase a).card := Finset.card_pos.mpr ⟨b,hb'⟩
  omega


/-- The normalized small-edge estimate for actual Euclidean sets. -/
theorem cardinality_le_twelve_shortest_edge {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (hd12 : d=12) :
    S.ncard ≤ 4+4*(d-1) := by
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
  have hh := normalized_twelve_edge_bound F x y L a b d
    (Finset.mem_univ a) (Finset.mem_univ b) hab hd hd12
    hax hay hbx hby hlen hsymm hmin hsq hstrict
  simpa [F,Set.fintypeCard_eq_ncard] using hh


/-- For a finite nontrilinear integral-distance set, a shortest edge of
length twelve forces at most 48 points. -/
theorem card_le_48_of_shortest_twelve {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (hdist : dist a.1 b.1 = 12)
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1) :
    S.ncard ≤ 48 := by
  have h := cardinality_le_twelve_shortest_edge hf htri hint a b hab 12 hdist hshort rfl
  norm_num at h
  exact h

#print axioms normalized_twelve_edge_bound
#print axioms cardinality_le_twelve_shortest_edge
#print axioms card_le_48_of_shortest_twelve
#print axioms twelve_focal_branch_card_le_one
#print axioms twelve_focal_branch_ordered
#print axioms normalized_twelve_minimal_slack_impossible
end Erdos213TwelveEdge
