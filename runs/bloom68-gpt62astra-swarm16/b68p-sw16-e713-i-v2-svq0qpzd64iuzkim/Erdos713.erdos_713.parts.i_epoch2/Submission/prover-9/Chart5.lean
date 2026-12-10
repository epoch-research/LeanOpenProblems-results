import FormalConjecturesUtil

/-!
# Affine charts of a nearly extremal quadrangle-free graph

Quantitative graph-theoretic ingredient for the characteristic obstruction
with a *family* of two forbidden graphs.
-/
namespace Plane713
open Finset Fintype SimpleGraph Function
open scoped Classical BigOperators
variable {V : Type*} [Fintype V]

/-- Any two distinct vertices have at most one common neighbor. -/
def LinearInc (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y u v⦄, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v

private noncomputable def hits (G : SimpleGraph V) (x y : V) : ℕ :=
  #(G.neighborFinset x ∩ G.neighborFinset y)

private theorem hit_le {G : SimpleGraph V} (hG : LinearInc G) (x y : V) (h : x ≠ y) :
    hits G x y ≤ 1 := by
  classical
  apply card_le_one.mpr
  simp only [mem_inter,mem_neighborFinset]
  exact fun a ha b hb ↦ hG h ha.1 ha.2 hb.1 hb.2

private theorem exists_common_of_hit {G : SimpleGraph V} (x y : V) (h : hits G x y ≠ 0) :
    ∃ z, G.Adj x z ∧ G.Adj y z := by
  have ht : (G.neighborFinset x ∩ G.neighborFinset y).Nonempty := card_pos.mp (Nat.pos_of_ne_zero h)
  simpa [Finset.Nonempty] using ht

/-- Count ordered wedges, including the `x=y` summands. -/
private theorem sum_hits (G : SimpleGraph V) : ∑ x, ∑ y, hits G x y = ∑ z, G.degree z ^ 2 := by
  classical
  let M (x z : V) : ℕ := if G.Adj z x then 1 else 0
  have hM z : ∑ x, M x z = G.degree z := by
    simp [M,degree,neighborFinset_eq_filter]
  have hhit x y : hits G x y = ∑ z, M x z * M y z := by
    calc
      _ = ∑ z : V, if z ∈ G.neighborFinset x ∩ G.neighborFinset y then 1 else 0 := by simp [hits]; congr 1; ext; simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hx : G.Adj z x <;> by_cases hy : G.Adj z y <;> simp_all [M, G.adj_comm x z, G.adj_comm y z]
  simp only [hhit]
  calc
    _ = ∑ x, ∑ z, ∑ y, M x z * M y z := by congr 1; ext x; exact Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, M x z * M y z := Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, hM, pow_two]

private noncomputable def miss (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter fun y ↦ x = y ∨ hits G x y = 0

private theorem hits_add_miss {G : SimpleGraph V} (hG : LinearInc G) (x : V) :
    (∑ y, hits G x y) + #(miss G x) = card V + G.degree x := by
  classical
  rw [show #(miss G x) = ∑ y : V, if x=y ∨ hits G x y = 0 then 1 else 0 by simp [miss]]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ y : V, (1 + if x = y then G.degree x else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases he : x=y
      · subst y
        simp [hits,add_comm]
      · have h₀ := hit_le hG x y he
        simp only [he,false_or,if_false]
        split <;> omega
    _ = _ := by simp [Finset.sum_add_distrib]

private noncomputable def defect (G : SimpleGraph V) (m : ℝ) (v : V) : ℝ :=
  ((G.degree v : ℝ) - m)^2 + #(miss G v)

private theorem total_defect {G : SimpleGraph V} (hG : LinearInc G) {m : ℕ} (hn : card V = m*m) :
    ∑ v, defect G (m:ℝ) v = 2*(m:ℝ)^4 - (2*m-1) * (2*#G.edgeFinset) := by
  have ht := Finset.sum_congr (s₁ := univ) rfl (fun (x : V) _ ↦ hits_add_miss hG x)
  rw [sum_add_distrib, sum_hits, sum_add_distrib,G.sum_degrees_eq_twice_card_edges] at ht
  simp [hn] at ht
  have he : (∑ v, (G.degree v : ℝ)^2) + ∑ v, (#(miss G v) : ℝ) =
     (m:ℝ)^4 + 2 * #G.edgeFinset := by
    exact_mod_cast (show _ = m^4 + _ from ht.trans (by ring))
  have hd : ∑ v, (G.degree v : ℝ) = 2 * #G.edgeFinset := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [defect,sub_sq,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,sum_const,card_univ,nsmul_eq_mul,hn,Nat.cast_mul]
  rw [← Finset.mul_sum, hd]
  nlinarith only [he]


/-- Three lines (indexed as the direction line, domain line, range line)
through a point at infinity. -/
structure Frame (G : SimpleGraph V) where
  h : V
  line : Fin 3 ↪ V
  lineAdj (i : Fin 3) : G.Adj h (line i)

namespace Frame
variable {G : SimpleGraph V} (F : Frame G)

noncomputable def anchors : Finset V := insert F.h (univ.map F.line)
noncomputable def arm (i : Fin 3) : Finset V := G.neighborFinset (F.line i) \ F.anchors
private noncomputable def crowded : Finset V := F.anchors ∪ G.neighborFinset F.h ∪
  univ.biUnion (fun i ↦ G.neighborFinset (F.line i)) ∪ univ.biUnion (fun i ↦ miss G (F.line i))
noncomputable def cloud : Finset V := F.crowdedᶜ

private theorem not_crowded {q : V} (hq : q ∈ F.cloud) :
    q ∉ F.anchors ∧ ¬G.Adj F.h q ∧ (∀ i, ¬G.Adj (F.line i) q) ∧ ∀ i, q ∉ miss G (F.line i) := by
  simpa [cloud,crowded,and_assoc] using hq

private theorem arm_pairwise (hG : LinearInc G) {i j : Fin 3} (hij : i≠j) :
    Disjoint (F.arm i) (F.arm j) := by
  refine disjoint_left.mpr fun x hx hy ↦ ?_
  have hx' := mem_sdiff.mp hx
  have hy' := mem_sdiff.mp hy
  have hxh := hG (F.line.injective.ne hij) (by simpa using hx'.1) (by simpa using hy'.1)
    (F.lineAdj i).symm (F.lineAdj j).symm
  exact hx'.2 (hxh ▸ mem_insert_self _ _)

private theorem choose_coord (i : Fin 3) (q : F.cloud) :
    ∃ z, z ∈ F.arm i ∧ G.Adj q z := by
  have hq := F.not_crowded q.property
  have hgood := hq.2.2.2 i
  have hh : hits G (F.line i) q ≠ 0 := fun h0 ↦ hgood (mem_filter.mpr ⟨mem_univ _, Or.inr h0⟩)
  obtain ⟨z,hz,hzq⟩ := exists_common_of_hit _ _ hh
  refine ⟨z,mem_sdiff.mpr ⟨by simpa using hz, ?_⟩,hzq⟩
  intro ha
  rcases mem_insert.mp ha with h|ha
  · exact hq.2.1 (h ▸ hzq.symm)
  · obtain ⟨j,-,rfl⟩ := mem_map.mp ha
    exact hq.2.2.1 j hzq.symm

noncomputable def coord (i : Fin 3) (q : F.cloud) : V := (F.choose_coord i q).choose

theorem coord_mem (i : Fin 3) (q : F.cloud) : F.coord i q ∈ F.arm i :=
  (F.choose_coord i q).choose_spec.1

theorem adj_coord (i : Fin 3) (q : F.cloud) : G.Adj q (F.coord i q) :=
  (F.choose_coord i q).choose_spec.2

/-- The triples indexed by the cloud are a partial Latin table:
any two of the three coordinates uniquely determine the third. -/
theorem coord_pair_inj (hG : LinearInc G) {i j : Fin 3} (hij : i ≠ j) :
    Injective (fun q : F.cloud ↦ (F.coord i q,F.coord j q)) := by
  intro q w hqw
  obtain ⟨hi,hj⟩ := Prod.mk.inj hqw
  apply Subtype.ext
  have hne : F.coord i q ≠ F.coord j q := fun h ↦
    disjoint_left.mp (F.arm_pairwise hG hij) (F.coord_mem i q) (h.symm ▸ F.coord_mem j q)
  exact hG hne (F.adj_coord i q).symm (F.adj_coord j q).symm
    (hi.symm ▸ (F.adj_coord i w).symm) (hj.symm ▸ (F.adj_coord j w).symm)

omit [Fintype V] in
private theorem upper_anchors : #F.anchors ≤ 4 := by
  simpa only [anchors,card_map,card_univ,Fintype.card_fin] using card_insert_le F.h (univ.map F.line)

private theorem arm_lower (i : Fin 3) : G.degree (F.line i) ≤ #(F.arm i) + 4 := by
  have h := card_sdiff_add_card_inter (G.neighborFinset (F.line i)) F.anchors
  have hu := (card_le_card (inter_subset_right (s₁ := G.neighborFinset (F.line i)) (s₂ := F.anchors))).trans F.upper_anchors
  change #(G.neighborFinset (F.line i)) ≤ #((G.neighborFinset (F.line i)) \ F.anchors) + 4
  omega

private theorem arm_upper (i : Fin 3) : #(F.arm i) ≤ G.degree (F.line i) := card_le_card sdiff_subset

private theorem cloud_lower : card V ≤ #F.cloud + (4 + G.degree F.h + (∑ i, G.degree (F.line i)) + ∑ i, #(miss G (F.line i))) := by
  have hb := @card_biUnion_le _ V _ (@univ (Fin 3) _) (fun i ↦ G.neighborFinset (F.line i))
  have hm := @card_biUnion_le _ V _ (@univ (Fin 3) _) (fun i ↦ miss G (F.line i))
  simp only [card_neighborFinset_eq_degree] at hb
  have hc : #F.crowded ≤ #F.anchors + #(G.neighborFinset F.h) + #(univ.biUnion fun i ↦ G.neighborFinset (F.line i)) + #(univ.biUnion fun i ↦ miss G (F.line i)) := by
    dsimp [crowded]; grw [card_union_le,card_union_le,card_union_le]; simp
  have ha := F.upper_anchors
  simp only [card_neighborFinset_eq_degree] at hc
  rw [cloud,card_compl]
  omega

end Frame


private theorem defect_nonneg (G : SimpleGraph V) (m : ℝ) (v : V) : 0 ≤ defect G m v := by
  unfold defect; positivity

private theorem defect_sq_le (G : SimpleGraph V) (m : ℝ) (v : V) :
    ((G.degree v : ℝ)-m)^2 ≤ defect G m v := le_add_of_nonneg_right (Nat.cast_nonneg _)

private theorem defect_miss_le (G : SimpleGraph V) (m : ℝ) (v : V) :
    (#(miss G v) : ℝ) ≤ defect G m v := le_add_of_nonneg_left (sq_nonneg _)

private theorem sum_neigh_good (G : SimpleGraph V) (S : Finset V) :
    (∑ x, #(S.filter (G.Adj x))) = ∑ v ∈ S, G.degree v := by
  classical
  calc _ = ∑ v ∈ S, #(univ.filter fun x ↦ G.Adj x v) := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
       _ = _ := by simp [degree,neighborFinset_eq_filter,G.adj_comm]

/-- With total squared and missing-pair defect at most `η⁴ m⁴`,
there is a chart with three arms of size `(1 ± 2η)m` and
at least `(1−8η)m²` transversal triples. -/
private theorem frame_of_defect (G : SimpleGraph V) {m : ℕ} (hn : card V = m*m)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1/10) (hm : 10 ≤ η*(m:ℝ))
    (hD : (∑ v, defect G (m:ℝ) v) ≤ η^4*(m:ℝ)^4) :
    ∃ F : Frame G, (∀ i, (1-2*η)*(m:ℝ) ≤ #(F.arm i) ∧ (#(F.arm i):ℝ) ≤ (1+2*η)*m) ∧
      (1-8*η)*(m:ℝ)^2 ≤ #F.cloud := by
  classical
  have hm0 : (0:ℝ) < m := by by_contra! h; nlinarith only [mul_nonpos_of_nonneg_of_nonpos hη0.le h,hm]
  have hη1 : η ≤ 1 := by linarith
  have hη2 : η^2 ≤ η := by nlinarith only [mul_le_mul_of_nonneg_left hη1 hη0.le]
  have hm1 : 10 ≤ (m:ℝ) := by nlinarith only [hm, mul_le_mul_of_nonneg_right hη1 hm0.le]
  let B : Finset V := univ.filter fun v ↦ η^2*(m:ℝ)^2 < defect G m v
  let S := Bᶜ
  have hsmall : (#B : ℝ) ≤ η^2*(m:ℝ)^2 := by
    apply le_of_mul_le_mul_right (a := η^2*(m:ℝ)^2) _ (by positivity)
    calc
      _ = ∑ _v ∈ B, η^2*(m:ℝ)^2 := by simp
      _ ≤ ∑ v ∈ B, defect G m v := by apply sum_le_sum; intro v hv; exact (mem_filter.mp hv).2.le
      _ ≤ ∑ v, defect G m v := sum_le_univ_sum_of_nonneg (fun _ ↦ defect_nonneg ..)
      _ ≤ _ := by nlinarith only [hD]
  have hSsize : (m:ℝ)^2/2 ≤ #S := by
    have hu : (#S:ℝ) + #B = (m:ℝ)^2 := by
      exact_mod_cast (show #S+#B=m^2 by simp [S,pow_two,←hn])
    nlinarith only [hsmall,hu,mul_le_mul_of_nonneg_right (hη2.trans hη) (sq_nonneg (m:ℝ))]
  have hg (v) (hv : v ∈ S) : ((1-η)*(m:ℝ) ≤ G.degree v ∧ (G.degree v:ℝ) ≤ (1+η)*m) ∧
      (#(miss G v):ℝ) ≤ η^2*m^2 := by
    have h : defect G m v ≤ η^2*m^2 := by simpa [S,B] using hv
    have habs := abs_le_of_sq_le_sq' (a := (G.degree v:ℝ)-m) (b := η*m)
      (by nlinarith only [(defect_sq_le G (m:ℝ) v).trans h]) (by positivity)
    exact ⟨⟨by linarith [habs.1],by linarith [habs.2]⟩,(defect_miss_le G (m:ℝ) v).trans h⟩
  have hfound : ∃ v : V, 3 ≤ #(S.filter (G.Adj v)) := by
    by_contra! h
    have htot : (∑ v ∈ S, G.degree v) ≤ card V * 2 := by
      rw [←sum_neigh_good]
      exact (sum_le_sum (fun v (_:v∈univ) ↦ (show #(S.filter (G.Adj v)) ≤ 2 by have := h v; omega))).trans_eq (by simp)
    have hbig : (#S:ℝ)*((1-η)*(m:ℝ)) ≤ ∑ v ∈ S, (G.degree v:ℝ) := by
      simpa using sum_le_sum (fun (v : V) hv ↦ (hg v hv).1.1)
    have htot' : ∑ v ∈ S, (G.degree v:ℝ) ≤ (m:ℝ)^2 * 2 := by exact_mod_cast (by simpa [hn,pow_two] using htot : (∑ v ∈ S,G.degree v) ≤ m^2*2)
    have h4 : 5 ≤ (1-η)*(m:ℝ) := by nlinarith only [hm1,mul_le_mul_of_nonneg_right hη hm0.le]
    nlinarith only [hbig,htot',mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (#S)),hSsize,sq_pos_of_pos hm0]
  obtain ⟨h,hh⟩ := hfound
  obtain ⟨emb⟩ : Nonempty (Fin 3 ↪ ↥(S.filter (G.Adj h))) := Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe] using hh)
  let F : Frame G := ⟨h, emb.trans (Embedding.subtype _), fun i ↦ (mem_filter.mp (emb i).2).2⟩
  have htyp i := hg (F.line i) (mem_filter.mp (emb i).2).1
  have dh : (G.degree h:ℝ) ≤ m + η^2*(m:ℝ)^2 := by
    have hv := (Finset.single_le_sum (f := defect G (m:ℝ)) (fun v _ ↦ defect_nonneg ..) (mem_univ h)).trans hD
    have hh' := abs_le_of_sq_le_sq' (a := (G.degree h:ℝ)-m) (b := η^2*(m:ℝ)^2)
      (by nlinarith only [(defect_sq_le G (m:ℝ) h).trans hv]) (by positivity)
    linarith [hh'.2]
  refine ⟨F,?_,?_⟩
  · intro i
    have hl : (G.degree (F.line i) : ℝ) ≤ #(F.arm i) + 4 := by exact_mod_cast F.arm_lower i
    have hu : (#(F.arm i) : ℝ) ≤ G.degree (F.line i) := by exact_mod_cast F.arm_upper i
    exact ⟨by linarith [(htyp i).1.1], by nlinarith only [hu,(htyp i).1.2,hm]⟩
  · have hs : (m:ℝ)^2 ≤ #F.cloud + (4 + G.degree h + (∑ i, (G.degree (F.line i):ℝ)) + ∑ i, (#(miss G (F.line i)):ℝ)) := by
      exact_mod_cast (by simpa [hn,pow_two,F] using F.cloud_lower : m^2 ≤ #F.cloud + (4+G.degree h + (∑ i, G.degree (F.line i)) + ∑ i, #(miss G (F.line i))))
    have hst : (∑ i, (G.degree (F.line i):ℝ)) ≤ 3*((1+η)*m) := by simpa using sum_le_sum fun i (_:i∈univ) ↦ (htyp i).1.2
    have hms : (∑ i, (#(miss G (F.line i)):ℝ)) ≤ 3*(η^2*m^2) := by simpa using sum_le_sum fun i (_:i∈univ) ↦ (htyp i).2
    nlinarith only [hs,dh,hst,hms,mul_le_mul_of_nonneg_right hη2 (sq_nonneg (m:ℝ)), mul_le_mul_of_nonneg_right hm hm0.le, hm1,mul_le_mul_of_nonneg_right hη hm0.le]


/-- Quantitative extraction from almost-extremal C4-free graphs on a square order. -/
theorem exists_near_affine_chart {G : SimpleGraph V} (hG : LinearInc G) {m : ℕ} (hn : card V = m*m)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1/10) (hm : 10 ≤ η^4*(m:ℝ))
    (he : (1-η^4/4)*(m:ℝ)^3 ≤ 2 * #G.edgeFinset) :
    ∃ F : Frame G, (∀ i, (1-2*η)*(m:ℝ) ≤ #(F.arm i) ∧ (#(F.arm i):ℝ) ≤ (1+2*η)*m) ∧
      (1-8*η)*(m:ℝ)^2 ≤ #F.cloud := by
  have hm₀ : 0 ≤ (m:ℝ) := by positivity
  have hη₁ : η ≤ 1 := by linarith
  have hη₄ : η^4 ≤ η := by simpa using pow_le_pow_of_le_one hη0.le hη₁ (show 1 ≤ 4 by decide)
  have hm1 : 10 ≤ η*(m:ℝ) := hm.trans (mul_le_mul_of_nonneg_right hη₄ hm₀)
  have hml : 10 ≤ (m:ℝ) := by nlinarith only [hm1,mul_le_mul_of_nonneg_right hη₁ hm₀]
  apply frame_of_defect G hn hη0 hη hm1
  rw [total_defect hG hn]
  have hgood := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(m:ℝ)-1 by linarith)
  have hpow := mul_le_mul_of_nonneg_right hm (pow_nonneg hm₀ 3)
  nlinarith only [hgood,hpow,mul_nonneg (pow_nonneg hη0.le 4) (pow_nonneg hm₀ 3)]


/-- The non-Fano selector as an injective alternating-path obstruction. -/
inductive Mark where
  | origin
  | line (i : Fin 3)
  | a (i : Fin 2)
  | x (i : Fin 3)
  | y (i : Fin 2)
  | q (i : Fin 4)
  deriving DecidableEq, Fintype

private def ai : Fin 4 → Fin 2 := ![0,1,0,1]
private def xi : Fin 4 → Fin 3 := ![0,1,1,2]
private def yi : Fin 4 → Fin 2 := ![0,0,1,1]

private def arrows : Mark → Mark → Prop
  | .origin,.line _ => True
  | .a _,.line j => j = 0
  | .x _,.line j => j = 1
  | .y _,.line j => j = 2
  | .a i,.q j => ai j = i
  | .x i,.q j => xi j = i
  | .y i,.q j => yi j = i
  | _,_ => False

def selector : SimpleGraph Mark where
  Adj u v := arrows u v ∨ arrows v u
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨by intro x; cases x <;> simp [arrows]⟩

/-- An alternating 4-path in the table gives a full copy of the selector. -/
private theorem path_to_selector {G : SimpleGraph V} (F : Frame G) (hG : LinearInc G)
    (q : Fin 4 ↪ F.cloud) (a : Fin 2 ↪ V) (x : Fin 3 ↪ V) (y : Fin 2 ↪ V)
    (ha : ∀ i, F.coord 0 (q i) = a (ai i)) (hx : ∀ i, F.coord 1 (q i) = x (xi i))
    (hy : ∀ i, F.coord 2 (q i) = y (yi i)) : selector ⊑ G := by
  classical
  have hma i : a i ∈ F.arm 0 := by fin_cases i <;> first
    | exact ha 0 ▸ F.coord_mem 0 (q 0)
    | exact ha 1 ▸ F.coord_mem 0 (q 1)
  have hmx i : x i ∈ F.arm 1 := by fin_cases i <;> first
    | exact hx 0 ▸ F.coord_mem 1 (q 0)
    | exact hx 1 ▸ F.coord_mem 1 (q 1)
    | exact hx 3 ▸ F.coord_mem 1 (q 3)
  have hmy i : y i ∈ F.arm 2 := by fin_cases i <;> first
    | exact hy 0 ▸ F.coord_mem 2 (q 0)
    | exact hy 2 ▸ F.coord_mem 2 (q 2)
  let g : Mark → V
    | .origin => F.h
    | .line i => F.line i
    | .a i => a i
    | .x i => x i
    | .y i => y i
    | .q i => q i
  have hh : F.h ∈ F.anchors := mem_insert_self _ _
  have hl i : F.line i ∈ F.anchors := mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have arm_na {i : Fin 3} {v : V} (hv : v ∈ F.arm i) : v ∉ F.anchors := (mem_sdiff.mp hv).2
  have arm_adj {i : Fin 3} {v : V} (hv : v ∈ F.arm i) : G.Adj v (F.line i) :=
    (show G.Adj (F.line i) v by simpa using (mem_sdiff.mp hv).1).symm
  have arms_diff {i j : Fin 3} (hij : i≠j) {u v : V} (hu : u ∈ F.arm i) (hv : v ∈ F.arm j) : u≠v :=
    fun huv ↦ disjoint_left.mp (F.arm_pairwise hG hij) hu (huv.symm ▸ hv)
  have hl_ne i : F.h ≠ F.line i := (F.lineAdj i).ne
  have hq_na i : (q i).1 ∉ F.anchors := (F.not_crowded (q i).2).1
  have hq_nd i j : (q i).1 ∉ F.arm j := fun hm ↦ (F.not_crowded (q i).2).2.2.1 j (arm_adj hm).symm
  have hom : ∀ u v, arrows u v → G.Adj (g u) (g v) := by
    rintro (_|i|i|i|i|i) (_|j|j|j|j|j) h <;> simp only [g] <;> try exact h.elim
    · exact F.lineAdj j
    all_goals first
      | subst j; exact arm_adj (hma i)
      | subst j; exact arm_adj (hmx i)
      | subst j; exact arm_adj (hmy i)
      | change ai j = i at h; subst i; rw [← ha]; exact (F.adj_coord _ _).symm
      | change xi j = i at h; subst i; rw [← hx]; exact (F.adj_coord _ _).symm
      | change yi j = i at h; subst i; rw [← hy]; exact (F.adj_coord _ _).symm
  have inject : Injective g := by
    rintro (_|i|i|i|i|i) (_|j|j|j|j|j) h <;> simp only [g] at h <;>
      first
      | rfl
      | exact congrArg _ (F.line.injective h)
      | exact congrArg _ (a.injective h)
      | exact congrArg _ (x.injective h)
      | exact congrArg _ (y.injective h)
      | exact congrArg _ (q.injective (Subtype.ext h))
      | exact (hl_ne _ h).elim
      | exact (hl_ne _ h.symm).elim
      | exact False.elim (by first
        | exact arm_na (hma _) (h ▸ hh)
        | exact arm_na (hma _) (h.symm ▸ hh)
        | exact arm_na (hmx _) (h ▸ hh)
        | exact arm_na (hmx _) (h.symm ▸ hh)
        | exact arm_na (hmy _) (h ▸ hh)
        | exact arm_na (hmy _) (h.symm ▸ hh)
        | exact arm_na (hma _) (h ▸ hl _)
        | exact arm_na (hma _) (h.symm ▸ hl _)
        | exact arm_na (hmx _) (h ▸ hl _)
        | exact arm_na (hmx _) (h.symm ▸ hl _)
        | exact arm_na (hmy _) (h ▸ hl _)
        | exact arm_na (hmy _) (h.symm ▸ hl _)
        | exact hq_na _ (h ▸ hh)
        | exact hq_na _ (h.symm ▸ hh)
        | exact hq_na _ (h ▸ hl _)
        | exact hq_na _ (h.symm ▸ hl _)
        | exact hq_nd _ _ (h ▸ hma _)
        | exact hq_nd _ _ (h.symm ▸ hma _)
        | exact hq_nd _ _ (h ▸ hmx _)
        | exact hq_nd _ _ (h.symm ▸ hmx _)
        | exact hq_nd _ _ (h ▸ hmy _)
        | exact hq_nd _ _ (h.symm ▸ hmy _)
        | apply arms_diff _ (hma _) (hmx _) h; decide
        | apply arms_diff _ (hma _) (hmy _) h; decide
        | apply arms_diff _ (hmx _) (hma _) h; decide
        | apply arms_diff _ (hmx _) (hmy _) h; decide
        | apply arms_diff _ (hmy _) (hma _) h; decide
        | apply arms_diff _ (hmy _) (hmx _) h; decide)
  exact ⟨⟨⟨g,fun {u v} h ↦ h.elim (hom u v) (fun hv ↦ (hom _ _ hv).symm)⟩,inject⟩⟩


/-- A table of partial permutations, completed arbitrarily at the missing
cells. On genuinely occupied cells, entries in every column are distinct. -/
structure AlmostTable (n : ℕ) where
  f : Fin n → Equiv.Perm (Fin n)
  used : Finset (Fin n × Fin n)
  latin ⦃a b x⦄ : (a,x) ∈ used → (b,x) ∈ used → f a x = f b x → a=b

namespace AlmostTable
variable {n : ℕ} (T : AlmostTable n)
def shift (a b : Fin n) : Equiv.Perm (Fin n) := (T.f a).trans (T.f b).symm
/-- No nonclosed alternating path of four occupied entries. -/
def NoPath : Prop := ∀ a b x, (a,x) ∈ T.used → (b,T.shift a b x) ∈ T.used →
    (a,T.shift a b x) ∈ T.used → (b,T.shift a b (T.shift a b x)) ∈ T.used →
    T.shift a b (T.shift a b x) = x
end AlmostTable

private theorem table_of_chart {G : SimpleGraph V} (hG : LinearInc G) (hfree : selector.Free G)
    (F : Frame G) {d : ℕ} (hd : ∀ i, #(F.arm i) ≤ d) :
    ∃ T : AlmostTable d, #T.used = #F.cloud ∧ T.NoPath := by
  classical
  let label (i : Fin 3) : F.arm i ↪ Fin d := Classical.choice (Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using hd i))
  let nm (i : Fin 3) (q : F.cloud) := label i ⟨F.coord i q, F.coord_mem i q⟩
  have eq_nm i q q' : nm i q = nm i q' ↔ F.coord i q = F.coord i q' := by
    dsimp [nm]; simp
  have hi {i j : Fin 3} (hij : i ≠ j) : Injective (fun q : F.cloud ↦ (nm i q,nm j q)) := by
    intro q q' h
    exact F.coord_pair_inj hG hij (Prod.ext ((eq_nm ..).mp (Prod.mk.inj h).1) ((eq_nm ..).mp (Prod.mk.inj h).2))
  have hrow (a : Fin d) : ∃ f : Equiv.Perm (Fin d), ∀ q : F.cloud, nm 0 q=a → f (nm 1 q) = nm 2 q := by
    let A := {q : F.cloud // nm 0 q = a}
    have hinj (i : Fin 3) (h0 : 0 ≠ i) : Injective (fun q : A ↦ nm i q.val) := by
      intro u v h
      exact Subtype.ext (hi h0 (Prod.ext (u.prop.trans v.prop.symm) h))
    obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj 1 (by decide)) (hinj 2 (by decide))
    exact ⟨f,fun q hq ↦ hf ⟨q,hq⟩⟩
  choose f hf using hrow
  let B := univ.image fun q : F.cloud ↦ (nm 0 q,nm 1 q)
  have hb {a x : Fin d} (h : (a,x) ∈ B) : ∃ q, nm 0 q=a ∧ nm 1 q=x ∧ nm 2 q=f a x := by
    obtain ⟨q,-,h'⟩ := mem_image.mp h
    obtain ⟨h0,h1⟩ := Prod.mk.inj h'
    exact ⟨q,h0,h1,h1 ▸ (hf a q h0).symm⟩
  let T : AlmostTable d := {
    f := f
    used := B
    latin := by
      rintro a b x ha hb' he
      obtain ⟨u,u0,u1,u2⟩ := hb ha
      obtain ⟨v,v0,v1,v2⟩ := hb hb'
      obtain rfl : u=v := hi (show (1:Fin 3)≠2 by decide) (Prod.ext (u1.trans v1.symm) (u2.trans (he.trans v2.symm)))
      exact u0.symm.trans v0 }
  refine ⟨T,?_,?_⟩
  · change #B = _
    dsimp only [B]; rw [card_image_of_injective univ (hi (by decide)),card_univ,Fintype.card_coe]
  · intro a b x a0 b1 a1 b2
    set τ := T.shift a b
    let x1 := τ x
    let x2 := τ x1
    change x2=x
    by_contra h20
    have h10 : x1 ≠ x := fun he ↦ h20 ((congrArg τ he).trans he)
    have h21 : x2 ≠ x1 := fun he ↦ h10 (τ.injective he)
    have hab : a ≠ b := by
      intro he; subst b
      apply h10
      simp [x1,τ,AlmostTable.shift]
    have eqf (z) : f b (τ z) = f a z := (f b).apply_symm_apply _
    have hy' : f a x ≠ f a x1 := (f a).injective.ne h10.symm
    obtain ⟨q0,h0a,h0x,h0y⟩ := hb a0
    obtain ⟨q1,h1a,h1x,h1y⟩ := hb b1
    obtain ⟨q2,h2a,h2x,h2y⟩ := hb a1
    obtain ⟨q3,h3a,h3x,h3y⟩ := hb b2
    change nm 1 q1 = x1 at h1x
    change nm 1 q2 = x1 at h2x
    change nm 1 q3 = x2 at h3x
    change nm 2 q1 = f b (τ x) at h1y
    rw [eqf] at h1y
    change nm 2 q2 = f a x1 at h2y
    change nm 2 q3 = f b (τ x1) at h3y
    rw [eqf] at h3y
    let pts : Fin 4 → F.cloud := ![q0,q1,q2,q3]
    have ha0 : Injective (![a,b] : Fin 2 → Fin d) := by intro i j hi; fin_cases i <;> fin_cases j <;> simp_all
    have hx0 : Injective (![x,x1,x2] : Fin 3 → Fin d) := by intro i j hi; fin_cases i <;> fin_cases j <;> simp_all
    have hy0 : Injective (![f a x,f a x1] : Fin 2 → Fin d) := by intro i j hi; fin_cases i <;> fin_cases j <;> simp_all
    have hiA i : nm 0 (pts i) = ![a,b] (ai i) := by fin_cases i <;> simp_all [pts,ai]
    have hiX i : nm 1 (pts i) = ![x,x1,x2] (xi i) := by fin_cases i <;> simp_all [pts,xi]
    have hiY i : nm 2 (pts i) = ![f a x,f a x1] (yi i) := by fin_cases i <;> simp_all [pts,yi]
    have inp : Injective pts := by
      intro i j he
      have h1 := ha0 ((hiA i).symm.trans ((congrArg (nm 0) he).trans (hiA j)))
      have h2 := hy0 ((hiY i).symm.trans ((congrArg (nm 2) he).trans (hiY j)))
      fin_cases i <;> fin_cases j <;> simp_all [ai,yi]
    let q : Fin 4 ↪ F.cloud := ⟨pts,inp⟩
    let aIt : Fin 2 → Fin 4 := ![0,1]
    let xIt : Fin 3 → Fin 4 := ![0,1,3]
    let yIt : Fin 2 → Fin 4 := ![0,2]
    have Ia (i) : ai (aIt i) = i := by fin_cases i <;> rfl
    have Ix (i) : xi (xIt i) = i := by fin_cases i <;> rfl
    have Iy (i) : yi (yIt i) = i := by fin_cases i <;> rfl
    have tr {k : ℕ} (i : Fin 3) (vals : Fin k ↪ Fin d) (idx : Fin 4 → Fin k) (sel : Fin k → Fin 4)
        (hI : LeftInverse idx sel) (hNm : ∀ j, nm i (pts j) = vals (idx j)) :
        ∃ e : Fin k ↪ V, ∀ j, F.coord i (q j) = e (idx j) := by
      let gg t := F.coord i (pts (sel t))
      have inj : Injective gg := by
        intro t t' he
        apply vals.injective
        calc
          _ = nm i (pts (sel t)) := by simpa only [hI t] using (hNm (sel t)).symm
          _ = _ := (eq_nm ..).mpr he
          _ = _ := by simpa only [hI t'] using hNm (sel t')
      refine ⟨⟨gg,inj⟩, fun j ↦ (eq_nm ..).mp ((hNm j).trans ?_)⟩
      simpa only [hI (idx j)] using (hNm (sel (idx j))).symm
    obtain ⟨ea,heA⟩ := tr 0 ⟨_,ha0⟩ ai aIt Ia hiA
    obtain ⟨ex,heX⟩ := tr 1 ⟨_,hx0⟩ xi xIt Ix hiX
    obtain ⟨ey,heY⟩ := tr 2 ⟨_,hy0⟩ yi yIt Iy hiY
    exact hfree (path_to_selector F hG q ea ex ey heA heX heY)


namespace AlmostTable
variable {d : ℕ} (T : AlmostTable d)

noncomputable def badTriples : Finset (Fin d × Fin d × Fin d) :=
  univ.filter fun (a,b,x) ↦ T.shift a b (T.shift a b x) ≠ x

/-- The arbitrary completions affect only a fourfold multiple of the hole count. -/
theorem badTriples_card (hT : T.NoPath) :
    #T.badTriples ≤ 4*d*(d^2-#T.used) := by
  classical
  let hole (a : Fin d) := univ.filter fun x ↦ (a,x) ∉ T.used
  let errs (a b : Fin d) := univ.filter fun x ↦ T.shift a b (T.shift a b x) ≠ x
  have hH : ∑ a, #(hole a) = d^2 - #T.used := by
    calc
      _ = ∑ a, ∑ x : Fin d, if (a,x) ∉ T.used then 1 else 0 := by simp only [Finset.sum_boole, hole, Nat.cast_id]
      _ = ∑ ax : Fin d × Fin d, if ax ∉ T.used then 1 else 0 := (Fintype.sum_prod_type (fun ax : Fin d × Fin d ↦ if ax ∉ T.used then (1:ℕ) else 0)).symm
      _ = #T.usedᶜ := by
        simp only [Finset.sum_boole,Nat.cast_id]
        congr 1; ext; simp
      _ = _ := by simp [Finset.card_compl,pow_two]
  have hc (a b) : #(errs a b) ≤ 2*(#(hole a)+#(hole b)) := by
    let s := T.shift a b
    have hs : errs a b ⊆ (hole a ∪ (hole b).map s.symm.toEmbedding ∪ (hole a).map s.symm.toEmbedding) ∪ (hole b).map (s.trans s).symm.toEmbedding := by
      intro z hz
      have hdff := (mem_filter.mp hz).2
      by_contra hn
      simp only [mem_union,Finset.mem_map_equiv,Equiv.symm_symm,Equiv.trans_apply, hole,mem_filter,mem_univ, true_and, not_or, not_not] at hn
      exact hdff (hT a b z hn.1.1.1 hn.1.1.2 hn.1.2 hn.2)
    apply (card_le_card hs).trans
    grw [card_union_le,card_union_le,card_union_le]; simp [two_mul]; omega
  have he : #T.badTriples = ∑ a,∑ b, #(errs a b) := by
    calc
      _ = ∑ abx : Fin d × Fin d × Fin d, if T.shift abx.1 abx.2.1 (T.shift abx.1 abx.2.1 abx.2.2) ≠ abx.2.2 then 1 else 0 := by simp only [Finset.sum_boole,badTriples,Nat.cast_id]
      _ = _ := by
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
        rw [Fintype.sum_prod_type]; simp only [Finset.sum_boole,errs,Nat.cast_id]
  rw [he]
  calc
    _ ≤ ∑ a, ∑ b, 2*(#(hole a)+#(hole b)) := by gcongr; apply hc
    _ = 4*d*(∑ a, #(hole a)) := by simp [←Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ = _ := by rw [hH]
end AlmostTable

/-- Near-maximal quadrangle-free selector-free graphs give a square table
with a nearly complete Latin relation whose two-direction shifts have order two
except on a vanishing fraction of their entries. -/
theorem near_table {G : SimpleGraph V} (hG : LinearInc G) (hNF : selector.Free G)
    {m : ℕ} (hn : card V = m*m) {η : ℝ} (hp : 0 < η) (hη : η ≤ 1/10)
    (hm : 10 ≤ η^4*(m:ℝ)) (he : (1-η^4/4)*(m:ℝ)^3 ≤ 2 * #G.edgeFinset) :
    ∃ d : ℕ, m ≤ d ∧ (d:ℝ) ≤ (1+3*η)*m ∧ ∃ T : AlmostTable d,
      (1-16*η)*(d:ℝ)^2 ≤ #T.used ∧ T.NoPath ∧ (#T.badTriples:ℝ) ≤ 64*η*(d:ℝ)^3 := by
  obtain ⟨F,ha,hq⟩ := exists_near_affine_chart hG hn hp hη hm he
  let d := ⌈(1+2*η)*(m:ℝ)⌉₊
  have hceil : (1+2*η)*(m:ℝ) ≤ d := Nat.le_ceil _
  have hle : (m:ℝ) ≤ d := by nlinarith only [hceil,mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) m)]
  have hη₄ : η^4 ≤ η := by simpa using pow_le_pow_of_le_one hp.le (by linarith : η ≤ 1) (show 1 ≤ 4 by decide)
  have hm₁ := hm.trans (mul_le_mul_of_nonneg_right hη₄ (Nat.cast_nonneg (α := ℝ) m))
  have hle' : (d:ℝ) ≤ (1+3*η)*m := by
    have h : (d:ℝ) < (1+2*η)*m+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  obtain ⟨T,ht,hp'⟩ := table_of_chart hG hNF F (d := d) (fun i ↦ by exact_mod_cast (ha i).2.trans hceil)
  have hused : (1-16*η)*(d:ℝ)^2 ≤ #T.used := by
    rw [←ht] at hq
    have hs := sq_le_sq₀ (Nat.cast_nonneg (α := ℝ) d) (show 0 ≤ (1+3*η)*m by positivity) |>.mpr hle'
    have hηsq : 9*η^2 ≤ η := by nlinarith only [mul_le_mul_of_nonneg_right hη hp.le]
    have hdiff := mul_le_mul_of_nonneg_right hηsq (sq_nonneg (m:ℝ))
    have hmn := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Nat.cast_nonneg m) (Nat.cast_nonneg d)).mpr hle) hp.le
    nlinarith only [hq,hs,hdiff,hmn,mul_nonneg hp.le (sq_nonneg (m:ℝ))]
  refine ⟨d,by exact_mod_cast hle,hle',T,hused,hp',?_⟩
  have hcard : #T.used ≤ d^2 := by simpa [pow_two] using card_le_univ T.used
  have h := T.badTriples_card hp'
  have hr : (#T.badTriples:ℝ) ≤ 4*d*((d:ℝ)^2-#T.used) := by exact_mod_cast (Nat.cast_le.mpr h : (#T.badTriples:ℝ) ≤ _)
  nlinarith only [hr,mul_le_mul_of_nonneg_left hused (Nat.cast_nonneg (α := ℝ) d)]

#print axioms near_table

end Plane713
namespace Plane713
open Finset Fintype SimpleGraph Function
open scoped Classical

def mark_id : Fin 15 → Mark := ![.line 0,.line 2,.q 1,.q 2,.line 1,.q 3,.q 0,.origin,.x 1,.a 1,.y 1,.a 0,.y 0,.x 2,.x 0]

def concreteEdges : Finset (Fin 15 × Fin 15) :=
  {(0,7),(1,7),(4,7),(2,8),(3,8),(4,8),(0,9),(2,9),(5,9),(1,10),(3,10),(5,10),
   (0,11),(3,11),(6,11),(1,12),(2,12),(6,12),(4,13),(5,13),(4,14),(6,14)}

def concreteNF : SimpleGraph (Fin 15) := fromRel (fun (a b : Fin 15) => (a,b) ∈ concreteEdges)

instance selectorDec : DecidableRel selector.Adj := fun u v ↦ by
  change Decidable (arrows u v ∨ arrows v u)
  cases u <;> cases v <;> dsimp [arrows] <;> infer_instance

set_option maxRecDepth 150000 in
set_option maxHeartbeats 800000 in
theorem concrete_sub_selector : concreteNF ⊑ selector := by
  have hi : Injective mark_id := by
    change ∀ a b : Fin 15, mark_id a = mark_id b → a=b
    decide
  have h : ∀ (a b : Fin 15), (fromRel (fun (u v : Fin 15) => (u,v) ∈ concreteEdges)).Adj a b → selector.Adj (mark_id a) (mark_id b) := by decide
  exact ⟨⟨⟨mark_id,fun {a b} ↦ h a b⟩,hi⟩⟩
end Plane713
namespace Plane713
open Finset Fintype SimpleGraph Function
open scoped Classical BigOperators
variable {V W : Type*} [Fintype V]

omit [Fintype V] in
private theorem map_linear {G : SimpleGraph V} (f : V ↪ W) (h : LinearInc G) : LinearInc (G.map f) := by
  intro a b c d hab hac hbc had hbd
  obtain ⟨a,c,hac,rfl,rfl⟩ := (map_adj f G _ _).mp hac
  obtain ⟨b,c',hbc,rfl,hc⟩ := (map_adj f G _ _).mp hbc
  obtain rfl := f.injective hc
  obtain ⟨a',d,had,ha,rfl⟩ := (map_adj f G _ _).mp had
  obtain rfl := f.injective ha
  apply congrArg f
  apply h (fun he ↦ hab (congrArg f he)) <;> first | assumption | exact map_adj_apply.mp hac | exact map_adj_apply.mp hbc | exact map_adj_apply.mp had | exact map_adj_apply.mp hbd

omit [Fintype V] in
private theorem free_map_nonisolated {U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    (f : V ↪ W) (h : H.Free G) (hn : ∀ u, ∃ v, H.Adj u v) : H.Free (G.map f) := by
  rintro ⟨g⟩
  have exists_lift (u) : ∃ v, f v = g u := by
    obtain ⟨w,hw⟩ := hn u
    obtain ⟨v,_,_,hv,_⟩ := (map_adj f G _ _).mp (g.toHom.map_adj hw)
    exact ⟨v,hv⟩
  choose l hl using exists_lift
  apply h
  have hi : Injective l := fun {a b} he ↦ g.injective ((hl a).symm.trans ((congrArg f he).trans (hl b)))
  refine ⟨⟨⟨l,fun {u v} huv ↦ (map_adj_apply (f := f)).mp ?_⟩, hi⟩⟩
  rw [hl, hl]; exact g.toHom.map_adj huv

private theorem concrete_nonisolated : ∀ u, ∃ v, concreteNF.Adj u v := by
  change ∀ u, ∃ v, (fromRel (fun (a b : Fin 15) ↦ (a,b) ∈ concreteEdges)).Adj u v
  decide

/-- Obtain a table directly from a graph of arbitrary (not necessarily square) order.
`concreteNF` has the pair list of the indexed non-Fano selector. -/
theorem chart_any_order {G : SimpleGraph V} (hG : LinearInc G) (hF : concreteNF.Free G)
    {η : ℝ} (hp : 0<η) (hη : η≤1/10) (hlarge : 100≤η^4 * Real.sqrt (card V))
    (he : (1-η^4/16) * Real.sqrt (card V)^3 ≤ 2*#G.edgeFinset) :
    ∃ d : ℕ, Real.sqrt (card V) ≤ d ∧ (d:ℝ) ≤ (1+4*η)*Real.sqrt (card V) ∧ ∃ T : AlmostTable d,
      (1-16*η)*(d:ℝ)^2 ≤ #T.used ∧ (#T.badTriples:ℝ) ≤ 64*η*(d:ℝ)^3 := by
  classical
  let R : ℝ := Real.sqrt (card V)
  let m := ⌈R⌉₊
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have h0 : R ≤ m := Nat.le_ceil R
  have h1 : (m:ℝ) ≤ R+1 := (Nat.ceil_lt_add_one hR).le
  have hsq : R^2 = card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsize : card V ≤ m*m := by
    have h := (sq_le_sq₀ hR (Nat.cast_nonneg m)).mpr h0
    rw [hsq,pow_two] at h; exact_mod_cast h
  let f : V ↪ Fin (m*m) := Classical.choice (Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hsize))
  let G' := G.map f
  have hc : #G'.edgeFinset = #G.edgeFinset := card_edgeFinset_map f G
  have hfree : selector.Free G' := fun h ↦ free_map_nonisolated f hF concrete_nonisolated (concrete_sub_selector.trans h)
  have hep : η^4 ≤ η := by simpa only [pow_one] using pow_le_pow_of_le_one hp.le (hη.trans (by norm_num)) (show 1≤4 by decide)
  have hmul := mul_le_mul_of_nonneg_right hep hR
  change 100≤η^4*R at hlarge
  have hR1 : 1 ≤ R := by nlinarith only [hlarge,hmul,mul_le_mul_of_nonneg_right hη hR]
  have hm3 : (m:ℝ)^3 ≤ R^3+7*R^2 := by
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) h1 3
    nlinarith only [hs,hR1,mul_le_mul_of_nonneg_left hR1 hR]
  have h3' : R^3 ≤ (m:ℝ)^3 := pow_le_pow_left₀ hR h0 3
  have hE' : (1-η^4/4)*(m:ℝ)^3 ≤ 2 * #G'.edgeFinset := by
    rw [hc]; change (1-η^4/16)*R^3 ≤ _ at he
    nlinarith only [hm3,he,mul_le_mul_of_nonneg_left h3' (pow_nonneg hp.le 4),mul_le_mul_of_nonneg_right hlarge (sq_nonneg R)]
  obtain ⟨d,hm,hd,T,hT,-,hE⟩ := near_table (map_linear f hG) hfree (Fintype.card_fin (m*m)) hp hη
    (by nlinarith only [hlarge,mul_le_mul_of_nonneg_left h0 (pow_nonneg hp.le 4)]) (by simpa only [G',edgeFinset,Set.toFinset_card,← Nat.card_eq_fintype_card] using hE')
  refine ⟨d, h0.trans (by exact_mod_cast hm), ?_, T,hT,hE⟩
  change (d:ℝ) ≤ (1+4*η)*R
  nlinarith only [hd,mul_le_mul_of_nonneg_left h1 (by positivity : 0≤1+3*η),hlarge,hmul,hη]

#print axioms chart_any_order
end Plane713
