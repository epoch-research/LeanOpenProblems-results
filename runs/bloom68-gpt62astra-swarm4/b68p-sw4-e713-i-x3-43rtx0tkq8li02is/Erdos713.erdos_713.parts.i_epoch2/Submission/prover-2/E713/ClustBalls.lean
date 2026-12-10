import Submission.E713.ClustRows

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology

noncomputable section
namespace E713.Port.Clustering

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : Panels G}

def regular (h : RowFacts r) (D t : ℝ) : Finset V :=
  univ.filter (fun a => deviation h D a ≤ t*D)

@[simp] theorem mem_regular {h : RowFacts r} {D t : ℝ} {a : V} :
    a ∈ regular h D t ↔ deviation h D a ≤ t*D := by simp [regular]

theorem regular_deg {h : RowFacts r} {D t : ℝ} {a : V} (ha : a ∈ regular h D t) :
    2*D - t*D ≤ G.degree a ∧ (G.degree a : ℝ) ≤ 2*D + t*D := by
  have he := abs_le.mp ((dev_deg h D a).trans (mem_regular.mp ha))
  constructor <;> linarith [he.1,he.2]

theorem regular_mass {h : RowFacts r} {D t : ℝ} {a : V} (ha : a ∈ regular h D t) :
    6*D - t*D ≤ rowMass r a ∧ rowMass r a ≤ 6*D + t*D := by
  have he := abs_le.mp ((dev_mass h D a).trans (mem_regular.mp ha))
  constructor <;> linarith [he.1,he.2]

def leak (r : Panels G) (T : Finset V) (a : V) : ℝ := ∑ b ∈ univ \ T, wt r a b

theorem leak_nonneg (r : Panels G) (T : Finset V) (a : V) : 0 ≤ leak r T a :=
  sum_nonneg (fun b _ => wt_nonneg r a b)

def ball (G : SimpleGraph V) (T : Finset V) (R : ℝ) (a : V) : Finset V :=
  T.filter (fun b => (distN G a b : ℝ) ≤ R)

@[simp] theorem mem_ball {T : Finset V} {R : ℝ} {a b : V} :
    b ∈ ball G T R a ↔ b ∈ T ∧ (distN G a b : ℝ) ≤ R := mem_filter

theorem self_in_ball {T : Finset V} {R : ℝ} {a : V} (ha : a ∈ T) (hR : 0 ≤ R) : a ∈ ball G T R a :=
  mem_ball.mpr ⟨ha, by simpa only [dist_self, Nat.cast_zero] using hR⟩

theorem ball_mono (T : Finset V) {R S : ℝ} (hrs : R ≤ S) (a : V) : ball G T R a ⊆ ball G T S a := by
  intro b hb; obtain ⟨hb,hd⟩ := mem_ball.mp hb; exact mem_ball.mpr ⟨hb,hd.trans hrs⟩

def holes (r : Panels G) : Finset V :=
  (univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ p ∉ r.A ∧
    Real.sqrt (Fintype.card V) ≤ (C G p.1 p.2 : ℝ))).image Prod.fst

theorem card_holes (r : Panels G) : (holes r).card ≤ r.missing := card_image_le

theorem no_hole {a b : V} (ha : a ∉ holes r) (hab : a ≠ b)
    (hc : Real.sqrt (Fintype.card V) ≤ (C G a b : ℝ)) : (a,b) ∈ r.A := by
  by_contra hn
  apply ha
  exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_univ _,hab,hn,hc⟩,rfl⟩

/-- Rows with small leakage have three other regular labels in their inner ball. -/
theorem inner_big {h : RowFacts r} {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (hs : t*D ≤ D/1000) {a : V} (ha : a ∈ regular h D t)
    (hl : leak r (regular h D t) a ≤ D/2) :
    4 ≤ (ball G (regular h D t) (22*t*D) a).card := by
  let T := regular h D t
  let B := ball G T (22*t*D) a
  have hBt : B ⊆ T := filter_subset ..
  have hpos : 0 < t*D := mul_pos ht hD
  have hself : a ∈ B := self_in_ball ha (by positivity)
  have hf : 10 * (∑ b ∈ T \ B, wt r a b) ≤ (G.degree a : ℝ) := by
    apply le_of_mul_le_mul_right _ hpos
    calc 10 * (∑ b ∈ T \ B, wt r a b) * (t*D)
        = ∑ b ∈ T \ B, wt r a b * (10*t*D) := by rw [← sum_mul]; ring
      _ ≤ ∑ b ∈ T \ B, wt r a b * (G.degree a - (C G a b : ℝ)) := by
        apply sum_le_sum; intro b hb
        obtain ⟨hbT,hbB⟩ := mem_sdiff.mp hb
        have hd : 22*t*D < (distN G a b : ℝ) := lt_of_not_ge (fun hx => hbB (mem_ball.mpr ⟨hbT,hx⟩))
        apply mul_le_mul_of_nonneg_left _ (wt_nonneg r a b)
        linarith only [hd,dist_identity G a b,(regular_deg ha).1,(regular_deg hbT).2]
      _ ≤ ∑ b, wt r a b * (G.degree a - (C G a b : ℝ)) :=
        sum_le_univ_sum_of_nonneg (fun b => mul_nonneg (wt_nonneg r a b)
          (sub_nonneg.mpr (by exact_mod_cast codeg_le G a b)))
      _ ≤ (G.degree a : ℝ) * gap h a := deficit h a
      _ ≤ (G.degree a : ℝ) * (t*D) := mul_le_mul_of_nonneg_left
        ((dev_gap h D a).trans (mem_regular.mp ha)) (by positivity)
  by_contra hn
  change ¬ 4 ≤ B.card at hn
  have hc : (B.erase a).card ≤ 2 := by rw [card_erase_of_mem hself]; omega
  have hnear : ∑ b ∈ B, wt r a b ≤ 2 * (G.degree a : ℝ) := by
    have he := B.sum_erase_add (wt r a) hself
    rw [wt_self,add_zero] at he
    rw [← he]
    calc ∑ b ∈ B.erase a, wt r a b ≤ ∑ b ∈ B.erase a, (G.degree a : ℝ) := sum_le_sum (fun b _ => wt_le_deg r a b)
      _ ≤ 2 * (G.degree a : ℝ) := by
        simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have h1 := sum_sdiff (f := wt r a) hBt
  have h2 := sum_sdiff (f := wt r a) (subset_univ T)
  change leak r T a + _ = _ at h2
  rw [← mass_eq] at h2
  change leak r T a ≤ _ at hl
  linarith only [h1,h2,hl,hnear,hf,(regular_mass ha).1,(regular_deg ha).2,hs,hD]

/-- If there is no omitted macro pair at this row, four *other* labels would exceed its mass. -/
theorem outer_small {h : RowFacts r} {D t : ℝ} (hD : 0 < D)
    (hmac : Real.sqrt (Fintype.card V) ≤ D) (ht : 0 < t) (hs : t*D ≤ D/1000)
    {a : V} (ha : a ∈ regular h D t) (hh : a ∉ holes r) :
    (ball G (regular h D t) (3*(22*t*D)) a).card ≤ 4 := by
  let B := ball G (regular h D t) (3*(22*t*D)) a
  have hself : a ∈ B := self_in_ball ha (by positivity)
  by_contra hn
  change ¬ B.card ≤ 4 at hn
  have hc : 4 ≤ (B.erase a).card := by rw [card_erase_of_mem hself]; omega
  have hm : 7*D ≤ rowMass r a := by
    calc 7*D = 4*((7/4)*D) := by ring
      _ ≤ ((B.erase a).card : ℝ)*((7/4)*D) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = ∑ _b ∈ B.erase a, (7/4)*D := by simp
      _ ≤ ∑ b ∈ B.erase a, wt r a b := by
        apply sum_le_sum; intro b hb
        obtain ⟨hne,hin⟩ := mem_erase.mp hb
        obtain ⟨hbT,hdb⟩ := mem_ball.mp hin
        have he : (7/4)*D ≤ (C G a b : ℝ) := by
          linarith only [dist_identity G a b, (regular_deg ha).1, (regular_deg hbT).1, hdb,hs,hD]
        have hm := no_hole hh hne.symm (hmac.trans (show D ≤ (C G a b : ℝ) by linarith))
        simpa only [wt,if_pos hm] using he
      _ ≤ rowMass r a := by rw [mass_eq]; exact sum_le_univ_sum_of_nonneg (wt_nonneg r a)
  linarith only [hm,(regular_mass ha).2,hs,hD]

/-- Two intersecting inner balls are within three radii of the first center. -/
theorem overlap {T : Finset V} {R : ℝ} {a c x : V} (hx : x ∈ ball G T R a) (hx' : x ∈ ball G T R c) :
    ball G T R c ⊆ ball G T (3*R) a := by
  intro y hy
  obtain ⟨hyT,hyR⟩ := mem_ball.mp hy
  have h1 := (mem_ball.mp hx).2
  have h2 := (mem_ball.mp hx').2
  rw [dist_comm G c x] at h2
  have h3 : (distN G a y : ℝ) ≤ distN G a x + (distN G x y : ℝ) := by exact_mod_cast dist_triangle G a x y
  have h4 : (distN G x y : ℝ) ≤ distN G x c + (distN G c y : ℝ) := by exact_mod_cast dist_triangle G x c y
  exact mem_ball.mpr ⟨hyT,by linarith⟩

end E713.Port.Clustering
