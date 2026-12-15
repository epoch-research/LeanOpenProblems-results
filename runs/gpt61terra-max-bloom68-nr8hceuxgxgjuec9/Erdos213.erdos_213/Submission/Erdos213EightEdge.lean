import Submission.Erdos213SmallEdge

/-!
# Shortest edges at most eight

Minimum-distance refinement of the focal-branch argument. The bound remains
conditional on the shortest edge and is not a universal obstruction.
-/
set_option maxHeartbeats 1000000
namespace Erdos213EightEdge
open EuclideanGeometry Erdos213ParityResearch Erdos213LacunaryGeometry
  Erdos213ThinStrips Erdos213ShortestEdgeBound Erdos213SmallEdge
open scoped EuclideanGeometry

/-- A branch with both focal distances at least d and distinct has at most
one point when d≤8. The ordered two-point numerical core. -/
theorem eight_focal_branch_ordered (d q beta sigma x₁ y₁ x₂ y₂ : ℝ)
    (r₁ s₁ r₂ s₂ c : ℕ)
    (hdone : 1 ≤ d) (hdsmall : d ≤ 8) (hb : 0 < beta)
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
    nlinarith [h₂sq,he₂.1]
  have hdprod : 0 ≤ d*(8-d) := mul_nonneg (by linarith) (by linarith)
  have ht₁big : d+1/2 ≤ t₁ := by simpa [t₁] using hmean₁
  have ht₁minus : 0 ≤ t₁-1 := by linarith
  have hdeltaSq : (t₁-1)^2 ≤ h₁^2 := by nlinarith only [h₁sq,ht₁big,hdprod]
  have hdeltaBound : t₁-h₁ ≤ 1 := by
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
  linarith [hdeltaBound,he₂pos,hcle,hdt]

/-- On the focal midline, two integral-distance points are impossible for a
shortest edge d≤8. -/
theorem eight_midline_cannot_two (d r s c : ℕ) (y z : ℝ)
    (hd : 0 < d) (hdsmall : d ≤ 8) (hr : d ≤ r)
    (hy : 4*y^2=4*(r : ℝ)^2-(d : ℝ)^2)
    (hz : 4*z^2=4*(s : ℝ)^2-(d : ℝ)^2)
    (hc : (c : ℝ)^2=(z-y)^2) (hcpos : 0 < c) : False := by
  have hd2le : d^2 ≤ 4*r^2 := by
    have hr0 : 0 ≤ r := Nat.zero_le _
    nlinarith
  let N : ℕ := 4*r^2-d^2
  have hNR : (N : ℝ)=4*(r : ℝ)^2-(d : ℝ)^2 := by
    dsimp [N]
    rw [Nat.cast_sub hd2le]
    push_cast
    ring
  let Q : ℚ := ((s : ℚ)^2-(r : ℚ)^2-(c : ℚ)^2)/(c : ℚ)
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcpos)
  have hlin : (s : ℝ)^2-(r : ℝ)^2-(c : ℝ)^2 = 2*y*(z-y) := by
    nlinarith only [hy,hz,hc]
  have hQR : (Q : ℝ)=((s : ℝ)^2-(r : ℝ)^2-(c : ℝ)^2)/(c : ℝ) := by
    simp [Q]
  have hQR2 : (Q : ℝ)^2=4*y^2 := by
    rw [hQR,hlin]
    calc
      _ = (2*y)^2*(z-y)^2/(c : ℝ)^2 := by ring
      _ = (2*y)^2 := by rw [←hc]; field_simp
      _ = 4*y^2 := by ring
  have hQrR : (Q : ℝ)^2=(N : ℝ) := by rw [hNR]; linarith [hQR2,hy]
  have hQr : Q^2=(N : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa using hQrR
  have hNsquare : IsSquare N := (Rat.isSquare_natCast_iff).mp
    ((isSquare_iff_exists_sq (N : ℚ)).mpr ⟨Q,hQr.symm⟩)
  obtain ⟨k,hk⟩ := (isSquare_iff_exists_sq N).mp hNsquare
  have hkR : (N : ℝ)=(k : ℝ)^2 := by exact_mod_cast hk
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (d : ℝ) ≤ r := by exact_mod_cast hr
  have hkltR : (k : ℝ) < 2*(r : ℝ) := by
    have hp : 0 < (d : ℝ)^2 := sq_pos_of_pos hdR
    nlinarith [hNR,hkR]
  have hklt : k < 2*r := by exact_mod_cast hkltR
  have hk1R : (k : ℝ)+1 ≤ 2*(r : ℝ) := by
    have hnat : k+1 ≤ 2*r := by omega
    exact_mod_cast hnat
  have hd8R : (d : ℝ) ≤ 8 := by exact_mod_cast hdsmall
  have hRpoly : (d : ℝ)^2 < 12*(d : ℝ)-9 := by
    have hp : 0 ≤ ((d : ℝ)-1)*(8-(d : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hp,hd1R]
  have hknear : 2*r < k+3 := by
    by_contra hn
    have hnk : (k : ℝ)+3 ≤ 2*(r : ℝ) := by
      have hn' : k+3 ≤ 2*r := by omega
      exact_mod_cast hn'
    have hs : (k : ℝ)^2 ≤ (2*(r : ℝ)-3)^2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).2 (by linarith)
    nlinarith only [hNR,hkR,hs,hRpoly,hrR]
  by_cases hk1 : k+1=2*r
  · have hk1R : (k : ℝ)+1=2*(r : ℝ) := by exact_mod_cast hk1
    have hh : (d : ℝ)^2+1=4*(r : ℝ) := by nlinarith only [hNR,hkR,hk1R]
    have hhN : d^2+1=4*r := by exact_mod_cast hh
    interval_cases d <;> norm_num at * <;> omega
  · have hk2 : k+2=2*r := by omega
    have hk2R : (k : ℝ)+2=2*(r : ℝ) := by exact_mod_cast hk2
    have hh : (d : ℝ)^2+4=8*(r : ℝ) := by nlinarith only [hNR,hkR,hk2R]
    have hhN : d^2+4=8*r := by exact_mod_cast hh
    interval_cases d <;> norm_num at * <;> omega

/-- The finite signed-branch bound for minimum edges up to eight. -/
theorem eight_focal_branch_card_le_one {α : Type*} (F : Finset α)
    (x y : α → ℝ) (r s : α → ℕ) (L : α → α → ℕ)
    (d q beta sigma : ℝ)
    (hdone : 1 ≤ d) (hdsmall : d ≤ 8) (hb : 0 < beta)
    (hunit : q^2+beta^2=1) (hsigma : sigma^2=1)
    (hr : ∀ u ∈ F, (r u : ℝ)^2=(x u)^2+(y u)^2)
    (hs : ∀ u ∈ F, (s u : ℝ)^2=(x u-d)^2+(y u)^2)
    (hdelta : ∀ u ∈ F, (r u : ℝ)-(s u : ℝ)=d*q)
    (hbranch : ∀ u ∈ F, y u=sigma*|y u|)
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
  · exact eight_focal_branch_ordered d q beta sigma (x u) (y u) (x v) (y v)
      (r u) (s u) (r v) (s v) (L u v) hdone hdsmall hb hunit hsigma
      (hr u hu) (hs u hu) (hr v hv) (hs v hv) (hdelta u hu) (hdelta v hv)
      (hbranch u hu) (hbranch v hv) (hmean u hu) (htri u hu) (htri v hv) horder
      (hstrict u hu v hv huv) (hsq u hu v hv)
  · exact eight_focal_branch_ordered d q beta sigma (x v) (y v) (x u) (y u)
      (r v) (s v) (r u) (s u) (L v u) hdone hdsmall hb hunit hsigma
      (hr v hv) (hs v hv) (hr u hu) (hs u hu) (hdelta v hv) (hdelta u hu)
      (hbranch v hv) (hbranch u hu) (hmean v hv) (htri v hv) (htri u hu) horder
      (hstrict v hv u hu (Ne.symm huv)) (hsq v hv u hu)

/-- At most 4d−1 points for any globally shortest integer edge d≤8. -/
theorem normalized_eight_edge_bound {α : Type*} (F : Finset α)
    (x y : α → ℝ) (L : α → α → ℕ) (a b : α) (d : ℕ)
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hd : 0 < d) (hdsmall : d ≤ 8)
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
    have hru : d ≤ L u a := hmin u (hG₀sub hu) a ha (hua u huG)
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
    exact eight_midline_cannot_two d (L u a) (L v a) (L u v) (y u) (y v)
      hd hdsmall hru hru2 hrv2 hc2 hcpos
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
    have hdsmallR : (d : ℝ) ≤ 8 := by exact_mod_cast hdsmall
    apply eight_focal_branch_card_le_one (C (k,e)) x y
      (fun u => L u a) (fun u => L u b) L (d : ℝ) q beta sigma
      (by exact_mod_cast hd) hdsmallR hbpos hunit hsig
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
theorem cardinality_le_eight_shortest_edge {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (hdsmall : d ≤ 8) :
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
  have hh := normalized_eight_edge_bound F x y L a b d
    (Finset.mem_univ a) (Finset.mem_univ b) hab hd hdsmall
    hax hay hbx hby hlen hsymm hmin hsq hstrict
  simpa [F,Set.fintypeCard_eq_ncard] using hh


/-- Any edge of length at most m≤8 controls the whole cardinality; the
shortest edge is selected internally. -/
theorem cardinality_le_of_distance_at_most_eight {S : Set ℝ²}
    (hf : S.Finite) (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (u v : S) (huv : u ≠ v) (m : ℕ) (hm : m ≤ 8)
    (huvm : dist u.1 v.1 ≤ (m : ℝ)) : S.ncard ≤ 3+4*(m-1) := by
  classical
  letI : Fintype S := hf.fintype
  let F : Finset (S × S) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hF : F.Nonempty := ⟨(u,v),by simp [F,huv]⟩
  obtain ⟨ab,habF,hmin⟩ := Finset.exists_min_image F
    (fun p => dist p.1.1 p.2.1) hF
  let a : S := ab.1
  let b : S := ab.2
  have hab : a ≠ b := (Finset.mem_filter.mp habF).2
  have hshort (p q : S) (hpq : p ≠ q) : dist a.1 b.1 ≤ dist p.1 q.1 :=
    hmin (p,q) (by simp [F,hpq])
  let d : ℕ := natDist a.1 b.1
  have hdist : dist a.1 b.1 = (d : ℝ) := (natDist_cast hint a.property b.property).symm
  have hdm : d ≤ m := by
    have hh : (d : ℝ) ≤ m := by rw [←hdist]; exact (hshort u v huv).trans huvm
    exact_mod_cast hh
  have hcard := cardinality_le_eight_shortest_edge hf htri hint a b hab d hdist hshort
    (hdm.trans hm)
  omega

/-- An n≥4k configuration with k≤8 has no edge of length at most k. -/
theorem large_card_distances {S : Set ℝ²}
    (hf : S.Finite) (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) (hcard : 4*k ≤ S.ncard)
    (u v : S) (huv : u ≠ v) : (k : ℝ)+1 ≤ dist u.1 v.1 := by
  have hnat : k+1 ≤ natDist u.1 v.1 := by
    by_contra hn
    have hnsmall : natDist u.1 v.1 ≤ k := by omega
    have hh : (natDist u.1 v.1 : ℝ) ≤ k := by exact_mod_cast hnsmall
    rw [natDist_cast hint u.property v.property] at hh
    have hc := cardinality_le_of_distance_at_most_eight hf htri hint u v huv k hk8 hh
    omega
  rw [←natDist_cast hint u.property v.property]
  exact_mod_cast hnat

#print axioms normalized_eight_edge_bound
#print axioms cardinality_le_eight_shortest_edge
#print axioms cardinality_le_of_distance_at_most_eight
#print axioms large_card_distances
#print axioms eight_focal_branch_ordered
#print axioms eight_midline_cannot_two
#print axioms eight_focal_branch_card_le_one
end Erdos213EightEdge
