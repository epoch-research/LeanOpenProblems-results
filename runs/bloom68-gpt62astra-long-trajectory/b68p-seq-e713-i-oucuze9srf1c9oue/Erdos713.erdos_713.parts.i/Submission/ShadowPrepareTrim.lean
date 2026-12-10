import Submission.ShadowSupportBasic

/-! Spanning degree truncation. To control the mass incident to a small set,
partition the *other endpoint* equitably. Each rectangle lies in a small
induced subgraph; this does not require independent edge sampling. -/

namespace Shadow713.Prepare
open Finset SimpleGraph Filter Support
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V]

abbrev mass (G : SimpleGraph V) : ℝ := ∑ v, (deg G v : ℝ)

theorem mass_darts (G : SimpleGraph V) : mass G = (darts G).card := by
  simp only [mass,card_darts,Nat.cast_sum]

theorem deg_degree (G : SimpleGraph V) (v : V) [DecidableRel G.Adj] : deg G v = G.degree v := by
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,deg]; congr 1; ext; simp

theorem mass_edges (G : SimpleGraph V) [DecidableRel G.Adj] : mass G = 2 * (G.edgeFinset.card : ℝ) := by
  simp only [mass,deg_degree,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]

theorem mass_extremal (G : SimpleGraph V) (hG : J.Free G) :
    mass G ≤ 2 * (extremalNumber (Fintype.card V) J : ℝ) := by
  classical
  rw [mass_edges]; gcongr; exact card_edgeFinset_le_extremalNumber hG

/-- Vertices whose current degree is strictly above the real cutoff. -/
def heavy (G : SimpleGraph V) (L : ℝ) := univ.filter fun v ↦ L < (deg G v : ℝ)

/-- Keep the vertex set and isolate the over-cap vertices. -/
def clip (G : SimpleGraph V) (L : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (deg G x : ℝ) ≤ L ∧ (deg G y : ℝ) ≤ L
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem clip_le (G : SimpleGraph V) (L : ℝ) : clip G L ≤ G := fun _ _ h ↦ h.1

theorem clip_cap (G : SimpleGraph V) {L : ℝ} (hL : 0 ≤ L) (x : V) : (deg (clip G L) x : ℝ) ≤ L := by
  by_cases h : (deg G x : ℝ) ≤ L
  · exact (Nat.cast_le.mpr (deg_sub (clip_le G L) x)).trans h
  · have he : nb (clip G L) x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy ↦ h (mem_nb.mp hy).2.1
    simpa only [← card_nb,he,card_empty,Nat.cast_zero] using hL

open Classical in
theorem interedges_mass (G : SimpleGraph V) (S : Finset V) :
    ((G.interedges S univ).card : ℝ) = ∑ v ∈ S, (deg G v : ℝ) := by
  rw [← Nat.cast_sum]; apply congrArg Nat.cast
  simp only [interedges_def,card_filter,sum_product,deg]

/-- Isolating a set loses at most twice its degree mass (ordered edges). -/
theorem clip_cost (G : SimpleGraph V) (L : ℝ) : mass G ≤ mass (clip G L) + 2*∑ v ∈ heavy G L, (deg G v : ℝ) := by
  classical
  let S := heavy G L
  have cover : darts G ⊆ darts (clip G L) ∪ (G.interedges S univ ∪ G.interedges univ S) := by
    rintro ⟨x,y⟩ he
    have h := mem_darts.mp he
    by_cases hx : (deg G x : ℝ) ≤ L
    · by_cases hy : (deg G y : ℝ) ≤ L
      · exact mem_union_left _ (mem_darts.mpr ⟨h,hx,hy⟩)
      · exact mem_union_right _ (mem_union_right _ (G.mem_interedges_iff.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hy⟩,h⟩))
    · exact mem_union_right _ (mem_union_left _ (G.mem_interedges_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hx⟩,mem_univ _,h⟩))
  have hs : (G.interedges univ S).card = (G.interedges S univ).card :=
    let _ := G.symm; Rel.card_interedges_comm _ _
  have hc := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  rw [hs] at hc
  rw [mass_darts,mass_darts,← interedges_mass]; change _ ≤ _ + 2 * ((G.interedges S univ).card : ℝ)
  exact_mod_cast (show (darts G).card ≤ (darts (clip G L)).card + 2*(G.interedges S univ).card by omega)

omit [Fintype V] in
open Classical in
private theorem rectangle_bound [DecidableEq V] (G : SimpleGraph V) (hG : J.Free G) (S T : Finset V) :
    ((G.interedges S T).card : ℝ) ≤ 2*(extremalNumber (S ∪ T).card J : ℝ) := by
  let U := S ∪ T
  let H := G.induce (U : Set V)
  have hf : J.Free H := fun c ↦ hG (c.trans (Embedding.induce (U : Set V)).isContained)
  let f (e : G.interedges S T) : darts H :=
    let h := G.mem_interedges_iff.mp e.2
    ⟨(⟨e.val.1,mem_union_left _ h.1⟩,⟨e.val.2,mem_union_right _ h.2.1⟩),mem_darts.mpr h.2.2⟩
  have hi : Function.Injective f := by
    intro x y h; exact Subtype.ext (congrArg (fun e : darts H ↦ (e.val.1.val,e.val.2.val)) h)
  calc
    _ ≤ ((darts H).card : ℝ) := Nat.cast_le.mpr (card_le_card_of_injective hi)
    _ = mass H := (mass_darts H).symm
    _ ≤ _ := by
      have hc : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
      simpa only [hc] using mass_extremal H hf

/-- Deterministic small-set estimate, with a fixed partition count `r`.
Only the hereditary upper bound at this exponent is used. -/
private theorem small_set {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (upper : ∀ m : ℕ, 2*(extremalNumber m J : ℝ) ≤ C*(m:ℝ)^a)
    {n r : ℕ} (hr : 0 < r) (hn : r ≤ n) (G : SimpleGraph (Fin n)) (hG : J.Free G)
    (S : Finset (Fin n)) (hS : (S.card : ℝ) ≤ (n:ℝ)/r) :
    (∑ v ∈ S, (deg G v : ℝ)) ≤ (C*3^a / (r:ℝ)^(a-1)) * (n:ℝ)^a := by
  classical
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hav : (1:ℝ) ≤ (n:ℝ)/r := (le_div_iff₀ hr').mpr (by simpa using (Nat.cast_le (α := ℝ)).mpr hn)
  obtain ⟨P,hP,hPr⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset (Fin n)) hr.ne' (by simpa using hn)
  have hp (T : Finset (Fin n)) (hT : T ∈ P.parts) :
      ((G.interedges S T).card : ℝ) ≤ C*(3*((n:ℝ)/r))^a := by
    have ht : T.card ≤ n / r + 1 := by simpa only [card_univ,Fintype.card_fin,hPr] using hP.card_part_le_average_add_one hT
    have hu : ((S ∪ T).card : ℝ) ≤ 3*((n:ℝ)/r) := by
      have h := (Nat.cast_le (α := ℝ)).mpr (card_union_le S T)
      have h' := (Nat.cast_le (α := ℝ)).mpr ht
      push_cast at h h'; linarith only [h,h',hS,hav,Nat.cast_div_le (α := ℝ) (m := n) (n := r)]
    exact (rectangle_bound G hG S T).trans ((upper _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hu ha) hC))
  rw [← interedges_mass,show (G.interedges S univ).card = _ from Rel.card_interedges_finpartition_right G.Adj S P,Nat.cast_sum]
  calc
    _ ≤ ∑ _T ∈ P.parts, C*(3*((n:ℝ)/r))^a := sum_le_sum hp
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,hPr,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity : 0 ≤ (n:ℝ)/r),
        Real.div_rpow (Nat.cast_nonneg n) hr'.le,Real.rpow_sub_one hr'.ne']
      field_simp

/-- At any superlinear power law one can cap the degrees at a fixed multiple
of the law's degree scale with an arbitrarily small coefficient loss. -/
theorem preliminary_trim {a C : ℝ} (ha : 1 < a) (hC : 0 < C)
    (upper : ∀ m : ℕ, 2*(extremalNumber m J : ℝ) ≤ C*(m:ℝ)^a) (η : ℝ) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), J.Free G →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ v, (deg H v : ℝ) ≤ D*(n:ℝ)^(a-1)) ∧
        mass G ≤ mass H + η*(n:ℝ)^a := by
  classical
  have ht := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨r,hr,hr₀⟩ := ((ht.eventually_ge_atTop (2*C*3^a/η)).and (eventually_gt_atTop (0:ℕ))).exists
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr₀
  have hsmall : 2*(C*3^a / (r:ℝ)^(a-1)) ≤ η := by
    rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hr' _)]
    change 2*C*3^a/η ≤ (r:ℝ)^(a-1) at hr
    linarith only [(div_le_iff₀ hη).mp hr]
  refine ⟨C*r,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop r] with n hn G hG
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hr₀.trans_le hn)
  let d := (n:ℝ)^(a-1)
  have hd : 0 < d := Real.rpow_pos_of_pos hn' _
  have he : (n:ℝ)^a = n*d := by dsimp [d]; rw [Real.rpow_sub_one hn'.ne']; field_simp
  let L := C*r*d
  classical
  let S := heavy G L
  have hcount : (S.card : ℝ)*L ≤ ∑ v ∈ S, (deg G v : ℝ) := by
    simpa only [nsmul_eq_mul] using S.card_nsmul_le_sum (fun v ↦ (deg G v : ℝ)) L (fun _ hv ↦ (mem_filter.mp hv).2.le)
  have hall : (S.card : ℝ)*L ≤ C*(n:ℝ)^a := hcount.trans <| (sum_le_univ_sum_of_nonneg (fun v ↦ Nat.cast_nonneg (deg G v))).trans
    ((mass_extremal G hG).trans (by simpa only [Fintype.card_fin] using upper n))
  have hS : (S.card : ℝ) ≤ (n:ℝ)/r := by
    rw [le_div_iff₀ hr']; rw [he] at hall
    exact le_of_mul_le_mul_right
      (show (S.card : ℝ)*r*(C*d) ≤ n*(C*d) by dsimp [L] at hall; linarith only [hall]) (mul_pos hC hd)
  have htail := small_set (by linarith : 0 ≤ a) hC.le upper hr₀ hn G hG S hS
  refine ⟨clip G L,clip_le ..,clip_cap _ (by dsimp [L]; positivity), (clip_cost G L).trans (add_le_add (le_refl _) ?_)⟩
  change 2*(∑ v ∈ S, (deg G v : ℝ)) ≤ _
  linarith only [htail,mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn'.le a)]

end
end Shadow713.Prepare
