import Submission.Capacity5

/-! Capacity of the non-dominant branches of a finite four-rectangle packing. -/
namespace Erdos101.Capacity
noncomputable section
open Finset
open scoped Classical

/-- Four-slot volume of a catalog; only the role-wise cardinalities enter. -/
def volume {S : Type*} (U : Fin 4 → Finset S) : ℝ := Real.sqrt (∏ i, ((U i).card:ℝ))

namespace Packing
variable {S C : Type*} [Fintype C] (D : Packing S C)
def cap (c : C) : ℝ := volume (D.bin · c)
lemma volume_pos : 0<volume D.host := Real.sqrt_pos.mpr <| prod_pos (fun i _ => by exact_mod_cast (D.host_ne i).card_pos)

lemma volume_weight (c : C) : D.w c*volume D.host = D.cap c := by
  have h : ∏ i, D.a i c = (∏ i, ((D.bin i c).card:ℝ)) / ∏ i, ((D.host i).card:ℝ) := by simp only [a,prod_div_distrib]
  have hh := D.volume_pos.ne'
  dsimp [volume] at hh
  simp only [w,h,Real.sqrt_div (by positivity : 0≤∏ i, ((D.bin i c).card:ℝ)),volume,cap]; exact div_mul_cancel₀ _ hh
lemma total_volume : ∑ c, D.cap c = D.Z*volume D.host := by simp only [Z,sum_mul,D.volume_weight]
lemma a_le_one (i : Fin 4) (c : C) : D.a i c ≤ 1 := by
  unfold a; apply (div_le_one (by exact_mod_cast (D.host_ne _).card_pos)).mpr
  exact_mod_cast card_le_card (D.sub i c)

lemma localized_pairs (G : Finset C) (U : Fin 4→Finset S) {i j : Fin 4} (hij : i≠j)
    (hu : ∀ c∈G, ∀k, D.bin k c ⊆ U k) :
    ∑ c∈G, D.a i c*D.a j c ≤ ((U i).card/(D.host i).card:ℝ)*((U j).card/(D.host j).card:ℝ) := by
  have hs : (G:Set C).PairwiseDisjoint (D.piece i j) := by
    intro c hc d hd hne; apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    exact hne (D.uniq hij (mem_product.mp hx).1 (mem_product.mp hx).2 (mem_product.mp hy).1 (mem_product.mp hy).2)
  have h : G.biUnion (D.piece i j) ⊆ U i ×ˢ U j := by
    intro p hp; obtain ⟨c,hc,hp⟩ := mem_biUnion.mp hp
    exact product_subset_product (hu c hc i) (hu c hc j) hp
  have hw := card_le_card h; rw [card_biUnion hs,card_product] at hw
  simp only [←D.norm_piece,←sum_div,box,card_product,Nat.cast_mul,div_mul_div_comm]
  apply div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)

lemma localized_capacity (G : Finset C) (U : Fin 4→Finset S) (hu : ∀ c∈G, ∀k, D.bin k c ⊆ U k) :
    ∑ c∈G, D.w c ≤ Real.sqrt (∏i, ((U i).card/(D.host i).card : ℝ)) := by
  let a := (fun i : Fin 4 => (U i).card/((D.host i).card : ℝ))
  have h (c : C) : D.w c=Real.sqrt (D.a 0 c*D.a 1 c)*Real.sqrt (D.a 2 c*D.a 3 c) := by
    unfold w; rw [←Real.sqrt_mul (mul_pos (D.a_pos ..) (D.a_pos ..)).le, Fin.prod_univ_four]; ring_nf
  simp only [h,Fin.prod_univ_four]; change _ ≤ Real.sqrt (a 0*a 1*a 2*a 3)
  rw [mul_assoc (a 0*a 1),Real.sqrt_mul (by dsimp [a]; positivity : 0≤a 0*a 1)]
  have hs := Real.sum_sqrt_mul_sqrt_le G (fun c => (mul_pos (D.a_pos 0 c) (D.a_pos 1 c)).le) (fun c => (mul_pos (D.a_pos 2 c) (D.a_pos 3 c)).le)
  exact hs.trans (mul_le_mul (Real.sqrt_le_sqrt (D.localized_pairs G U (i:=0) (j:=1) (by decide) hu))
    (Real.sqrt_le_sqrt (D.localized_pairs G U (i:=2) (j:=3) (by decide) hu)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Every other center's rectangle uses only outside labels in at least three roles. -/
lemma color_other (c : C) : ∃ j : C→Fin 4, ∀d, d≠c → ∀i, i≠j d → D.bin i d ⊆ D.host i \ D.bin i c := by
  let B (d : C) (i : Fin 4) := (D.bin i d ∩ D.bin i c).Nonempty
  let j (d : C) := if h : ∃i, B d i then h.choose else 0
  refine ⟨j,fun d hd i hi x hx => mem_sdiff.mpr ⟨D.sub i d hx,?_⟩⟩
  intro hc
  have hh : ∃u, B d u := ⟨i,⟨x,mem_inter.mpr ⟨hx,hc⟩⟩⟩
  have hj : B d (j d) := by simp only [j,dif_pos hh]; exact hh.choose_spec
  obtain ⟨y,hy⟩ := hj
  exact hd (D.uniq hi hx (mem_inter.mp hy).1 hc (mem_inter.mp hy).2)

lemma tail_sum (c : C) {e : ℝ} (he : 0≤e) (hu : ∀i, 1-e ≤ D.a i c) :
    ∑ d ∈ univ.erase c, D.w d ≤ 4*e*Real.sqrt e := by
  obtain ⟨color,hcol⟩ := D.color_other c
  let A : Finset C := univ.erase c
  let G (j : Fin 4) := A.filter (fun d => color d=j)
  let U (j i : Fin 4) := if i=j then D.host i else D.host i \ D.bin i c
  have hm (j i : Fin 4) : ((U j i).card/(D.host i).card:ℝ) ≤ if i=j then 1 else e := by
    by_cases hij : i=j
    · simp [U,hij,(D.host_ne _).card_ne_zero]
    · simp only [U,if_neg hij,card_sdiff_of_subset (D.sub i c),Nat.cast_sub (card_le_card (D.sub i c)),sub_div,div_self (by exact_mod_cast (D.host_ne i).card_ne_zero : ((D.host i).card:ℝ)≠0)]
      change 1-D.a i c ≤ e; linarith [hu i]
  have hsum (j : Fin 4) : ∑ d ∈ G j, D.w d ≤ e*Real.sqrt e := by
    have h := D.localized_capacity (G j) (U j) (by
      intro d hd i; by_cases hij : i=j
      · simpa only [U,if_pos hij] using D.sub i d
      · obtain ⟨ha,hcolor⟩ := mem_filter.mp hd
        exact (hcol d (ne_of_mem_erase ha) i (hcolor ▸ hij) |>.trans (by simp [U,hij])))
    have hprod := prod_le_prod (s:=univ) (fun i _ => (by positivity : 0≤((U j i).card/(D.host i).card:ℝ))) (fun i _ => hm j i)
    apply (h.trans (Real.sqrt_le_sqrt hprod)).trans_eq
    have heq : ∏ i : Fin 4, (if i=j then (1:ℝ) else e)=e^2*e := by fin_cases j <;> norm_num [Fin.prod_univ_four,pow_two] <;> simp_all
    rw [heq,Real.sqrt_mul (sq_nonneg e),Real.sqrt_sq he]
  have hh : ∑ d ∈ A, D.w d = ∑ j, ∑ d∈G j, D.w d := by
    simp [G,sum_filter]; rw [sum_comm]; simp
  exact hh.le.trans ((sum_le_sum (fun j _ => hsum j)).trans_eq (by simp;ring))

/-- The first three slots have bounded, separated complex slopes in protected disks.
This proposition makes no assumptions on later *subpatterns*, or on the fourth slope. -/
def Geometry (K ε : ℝ) : Prop :=
    ∃ (m b : C→ℂ) (t y : Fin 3 → S → ℂ) (τ : Fin 3→ℂ),
    Function.Injective (fun c => (m c,b c)) ∧
    (∀ c i x, x∈D.bin i.castSucc c → y i x = m c*t i x + b c) ∧
    (∀ c i x, x∈D.bin i.castSucc c → ‖t i x‖≤K) ∧
    (∀ c i j, i≠j → ∀ x∈D.bin i.castSucc c,∀ z∈D.bin j.castSucc c, 1≤K*‖t i x - t j z‖) ∧
    (∀ i, ‖τ i‖≤K) ∧ (∀ i j, i≠j → 1≤K*‖τ i-τ j‖) ∧
    (∀ c i x, x∈D.bin i.castSucc c → ‖t i x - τ i‖≤ε)

private lemma cap_smallest (c : C) (j : Fin 4) : D.cap c ≤ Real.sqrt (D.a j c)*volume D.host := by
  rw [←D.volume_weight]; apply mul_le_mul_of_nonneg_right _ D.volume_pos.le; apply Real.sqrt_le_sqrt
  have h := prod_le_prod_of_subset_of_le_one (f:=(D.a · c)) (s:={j}) (t:=univ)
    (subset_univ _) (fun i _ => (D.a_pos i c).le) (fun i _ _ => D.a_le_one i c)
  simpa using h



/-- Local dichotomy in actual parent/child capacities and mark counts, directly in
`Peel17.terminal_extraction`'s form. `n c` counts the marked events in the child;
strict decrease follows for example from `strict_count` with ≥2 nonempty children. -/
theorem saturated_split (K : ℝ) (hK : 1≤K) : ∃ ε : ℝ, 0<ε ∧ ∀δ:ℝ,0<δ →
    ∃ θ : ℝ, 0<θ ∧ θ≤1 ∧ ∀ {S C : Type*} [Fintype C] (D : Packing S C), D.Geometry K ε →
    ∀n : C→ℕ, (∀c, (n c:ℝ) ≤ D.cap c) → (∀c, n c < ∑d,n d) →
    (δ/2)*volume D.host ≤ ((∑d,n d : ℕ):ℝ) →
    (∑c, D.cap c) ≤ (1-θ)*volume D.host ∨ ∃ c, n c < ∑d,n d ∧
        ∃e : ℝ, 0≤e ∧ e≤1 ∧ D.cap c ≤ (1-e/2)*volume D.host ∧
          (1-e/4)*((∑d,n d : ℕ):ℝ) ≤ n c := by
  obtain ⟨ε,he,hgap⟩ := large_child K hK
  refine ⟨ε,he,fun δ hδ => ?_⟩
  obtain ⟨θ,ht,h⟩ := hgap ((δ/40)^2) (by positivity)
  refine ⟨min θ 1,lt_min ht (by norm_num),min_le_right ..,?_⟩
  intro S C _ D hgeom n hn hlt hdens
  obtain ⟨m,b,t,y,τ,hg,hp,htn,hs,htτ,hsτ,hε⟩ := hgeom
  by_cases hdef : D.Z ≤ 1-min θ 1
  · left; rw [D.total_volume]; exact mul_le_mul_of_nonneg_right hdef D.volume_pos.le
  have hZ : 1-θ ≤ D.Z := by linarith [min_le_left θ 1]
  obtain ⟨c,hc⟩ := h D m b t y τ hg hp htn hs htτ hsτ hε hZ
  obtain ⟨i,_,hmin⟩ := exists_min_image univ (D.a · c) univ_nonempty
  let e := 1-D.a i c
  have h0 : 0≤e := sub_nonneg.mpr (D.a_le_one i c)
  have h1 : e≤1 := sub_le_self _ (D.a_pos i c).le
  have ha : e ≤ (δ/40)^2 := by dsimp [e]; linarith only [hc i]
  have hsqrt : Real.sqrt e ≤ δ/40 := (Real.sqrt_le_sqrt ha).trans_eq (Real.sqrt_sq (by positivity))
  have hre : 1-e = D.a i c := by dsimp [e]; ring
  have hv := D.cap_smallest c i
  have hvs : Real.sqrt (D.a i c) ≤ 1-e/2 := by
    rw [←hre,Real.sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg e]
  right; refine ⟨c,hlt c,e,h0,h1,hv.trans (mul_le_mul_of_nonneg_right hvs D.volume_pos.le),?_⟩
  have htail := D.tail_sum c h0 (fun j => hre ▸ hmin j (mem_univ _))
  have hnum : ∑d ∈ univ.erase c, (n d:ℝ) ≤ 4*e*Real.sqrt e*volume D.host := by
    apply (sum_le_sum (fun d _ => hn d)).trans
    simpa only [sum_mul,D.volume_weight] using mul_le_mul_of_nonneg_right htail D.volume_pos.le
  have hbound : 4*e*Real.sqrt e*volume D.host ≤ (e/4)*((∑d,n d:ℕ):ℝ) := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 4*e by positivity)) D.volume_pos.le
    nlinarith only [hm,mul_le_mul_of_nonneg_left hdens h0, mul_nonneg h0 (mul_nonneg hδ.le D.volume_pos.le)]
  have hN := sum_erase_add univ (fun d => (n d:ℝ)) (mem_univ c)
  push_cast; push_cast at hbound; linarith only [hnum,hbound,hN]

end Packing
end
end Erdos101.Capacity

