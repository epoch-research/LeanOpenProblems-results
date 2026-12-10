import Submission.CoarseHereditary

/-! # Unbalanced incidence, degree trimming and heavy partners

Sample the larger set down to the cardinality of the smaller, retaining at least
its original incidence per vertex. The edge estimate is used on the induced graph
on the union, so the two sets do not have to be disjoint.
-/
namespace E713
open Finset SimpleGraph Capture
open scoped Classical
noncomputable section
namespace Coarse

/-- Fixed-size sampling with at least the population mean. Deterministically erase
one minimum-weight label at a time. -/
private lemma sample_mean {V : Type*} (w : V → ℝ) (T : Finset V) (m : ℕ)
    (hm : 0 < m) (hmT : m ≤ T.card) : ∃ U ⊆ T, U.card = m ∧
    (∑ x ∈ T, w x) / T.card ≤ (∑ x ∈ U, w x) / U.card := by
  induction T using Finset.strongInductionOn with | _ T ih
  by_cases he : m = T.card
  · exact ⟨T,Subset.rfl,he.symm,le_rfl⟩
  obtain ⟨a,ha,hmin⟩ := T.exists_min_image w (card_pos.mp (hm.trans_le hmT))
  let T' := T.erase a
  have hc : T'.card + 1 = T.card := card_erase_add_one ha
  have h' : m ≤ T'.card := by omega
  obtain ⟨U,hu,hu',hmean⟩ := ih T' (erase_ssubset ha) h'
  refine ⟨U,hu.trans (erase_subset ..),hu',le_trans ?_ hmean⟩
  apply (div_le_div_iff₀ (by exact_mod_cast hm.trans_le hmT) (by exact_mod_cast hm.trans_le h')).mpr
  have bd : (T'.card:ℝ)*w a ≤ ∑ x ∈ T', w x := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := T') fun x hx => hmin x (erase_subset _ _ hx)
  have hc' : (T'.card:ℝ) + 1 = (T.card:ℝ) := by exact_mod_cast hc
  have eq : ∑ x ∈ T', w x + w a = ∑ x ∈ T, w x := T.sum_erase_add w ha
  rw [← eq,← hc']; linarith only [bd]

private lemma inc_on_union {V : Type} [Fintype V] (G : SimpleGraph V) (S U : Finset V) :
    (pairs G.Adj S U).card ≤ 2*(G.induce (↑(S ∪ U) : Set V)).edgeFinset.card := by
  let W := S ∪ U
  let B := G.induce (↑W : Set V)
  let f (p : W × W) : V × V := (p.1.val,p.2.val)
  have sub : pairs G.Adj S U ⊆ (pairs B.Adj univ univ).image f := by
    rintro ⟨x,y⟩ h
    obtain ⟨hm,hg⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    let x' : W := ⟨x, mem_union_left _ hx⟩
    let y' : W := ⟨y, mem_union_right _ hy⟩
    exact mem_image.mpr ⟨(x',y'),mem_filter.mpr ⟨by simp,hg⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (inc_univ B))

/-- Oriented incidence bound for two sets, with the smaller set first. -/
theorem incidence_of_hereditary (hered : HereditaryBound) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), H.Free G → ∀ S A : Finset V, S.card ≤ A.card →
    ((pairs G.Adj S A).card:ℝ) ≤ C * A.card * Real.sqrt S.card := by
  obtain ⟨c,hc,bound⟩ := hered
  have cp : 0 < c := lt_of_lt_of_le one_pos hc
  refine ⟨8*c,by positivity,?_⟩
  intro V _ G free S A le
  by_cases hS : S.card = 0
  · have e := card_eq_zero.mp hS; simp [e,pairs]
  have sp : 0 < S.card := Nat.pos_of_ne_zero hS
  have sr : 0 < (S.card:ℝ) := by exact_mod_cast sp
  have ar : 0 < (A.card:ℝ) := by exact_mod_cast sp.trans_le le
  let w (y : V) : ℝ := (row G.Adj S y).card
  have weight (T : Finset V) : (∑ y ∈ T, w y) = ((pairs G.Adj S T).card:ℝ) := by
    rw [card_pairs_swap (fun _ _ h => h.symm) S T,card_pairs,Nat.cast_sum]
  obtain ⟨U,_,eq,mean⟩ := sample_mean w A S.card sp le
  rw [weight,weight,eq] at mean
  let W := S ∪ U
  let B := G.induce (↑W : Set V)
  have fb : H.Free B := fun h => free (h.trans ⟨Copy.induce G W⟩)
  have order : Fintype.card (↑(W : Set V)) = W.card := Fintype.card_coe W
  have hB := bound B fb
  rw [order] at hB
  have hW : (W.card:ℝ) ≤ 2*(S.card:ℝ) := by
    have le' := card_union_le S U
    exact_mod_cast (show W.card ≤ 2*S.card by change (S ∪ U).card ≤ _; omega)
  have hroot : Real.sqrt W.card ≤ 2*Real.sqrt S.card := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
    nlinarith only [hW, Real.sq_sqrt sr.le,sr.le]
  have bal : ((pairs G.Adj S U).card:ℝ) ≤ ((8*c)*Real.sqrt S.card)*S.card := calc
    _ ≤ 2*ec B := by exact_mod_cast inc_on_union G S U
    _ ≤ 2*(c*((W.card:ℝ)*Real.sqrt W.card)) := mul_le_mul_of_nonneg_left hB (by norm_num)
    _ ≤ 2*(c*((2*(S.card:ℝ))*(2*Real.sqrt S.card))) := by gcongr
    _ = _ := by ring
  have res := (div_le_iff₀ ar).mp (mean.trans ((div_le_iff₀ sr).mpr bal))
  linarith only [res]

private def isolate {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ S ∧ y ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private lemma isolate_loss {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.edgeFinset.card ≤ (isolate G S).edgeFinset.card + (pairs G.Adj S univ).card := by
  have sub : pairs G.Adj univ univ ⊆ pairs (isolate G S).Adj univ univ ∪
      (pairs G.Adj S univ ∪ pairs G.Adj univ S) := by
    rintro ⟨x,y⟩ h
    have e := (mem_filter.mp h).2
    by_cases hx : x ∈ S
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,e⟩))
    by_cases hy : y ∈ S
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hy⟩,e⟩))
    · apply mem_union_left; simp only [pairs,mem_filter]; exact ⟨by simp,e,hx,hy⟩
  have bd := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  rw [inc_univ,inc_univ,card_pairs_swap (fun _ _ h => h.symm) univ S] at bd
  omega

/-- A codegree row is a degree row restricted to the root neighborhood. -/
lemma inc_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) (S : Finset V) :
    (pairs G.Adj S (N G x)).card = ∑ y ∈ S, cg G x y := by
  rw [card_pairs]; apply sum_congr rfl; intro y _
  rw [← common_card]; congr 1; ext z; simp [row]

lemma cg_le_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) : cg G x y ≤ (N G x).card :=
  card_le_card inter_subset_left

end Coarse
open Coarse

/-- Isolate high-degree vertices, keeping the original ground type. -/
theorem trimBound : TrimBound := by
  obtain ⟨C,hC,inc⟩ := incidence_of_hereditary hereditaryBound
  intro ε hε
  let D := C^2/ε
  have hD : 0 < D := div_pos (sq_pos_of_pos hC) hε
  refine ⟨D,hD,?_⟩
  intro V _ G free
  let n := Fintype.card V
  let s := Real.sqrt (n:ℝ)
  have ss : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  let A := univ.filter (fun x => D*s < (G.degree x:ℝ))
  let r := Real.sqrt (A.card:ℝ)
  have rr : r^2 = (A.card:ℝ) := Real.sq_sqrt (by positivity)
  let J := (pairs G.Adj A univ).card
  have upper : (J:ℝ) ≤ C*n*r := by simpa only [card_univ] using inc G free A univ (by simpa only [card_univ] using A.card_le_univ)
  have lower : (A.card:ℝ)*(D*s) ≤ (J:ℝ) := by
    change _ ≤ ((pairs G.Adj A univ).card:ℝ)
    simp only [card_pairs,row_univ,card_neighborFinset_eq_degree,Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := A) (fun x hx => ((mem_filter.mp hx).2 : D*s < (G.degree x:ℝ)).le)
  have small : D*r ≤ C*s := by
    by_cases hA : A.card = 0
    · simp only [r,hA,Nat.cast_zero,Real.sqrt_zero,mul_zero]; exact mul_nonneg hC.le (Real.sqrt_nonneg _)
    have rp : 0 < r := Real.sqrt_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hA)
    have sp : 0 < s := Real.sqrt_pos_of_pos (by exact_mod_cast (Nat.pos_of_ne_zero hA).trans_le A.card_le_univ)
    apply le_of_mul_le_mul_right _ (mul_pos rp sp)
    calc
      D*r*(r*s) = (A.card:ℝ)*(D*s) := by rw [← rr]; ring
      _ ≤ (J:ℝ) := lower
      _ ≤ C*n*r := upper
      _ = C*s*(r*s) := by rw [← ss]; ring
  have rate : C*r ≤ ε*s := by
    apply le_of_mul_le_mul_left _ hC
    have eq : ε*D = C^2 := by dsimp [D]; field_simp
    have h := mul_le_mul_of_nonneg_left small hε.le
    rw [← mul_assoc,eq] at h
    linarith only [h]
  let G' := isolate G A
  have sub : G' ≤ G := fun _ _ h => h.1
  refine ⟨G',sub,?_,?_⟩
  · intro x
    by_cases hx : x ∈ A
    · have eq : N G' x = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h => (memN.mp h).2.1 hx)
      change ((N G' x).card:ℝ) ≤ D*s
      simp only [eq,card_empty,Nat.cast_zero]; exact mul_nonneg hD.le (Real.sqrt_nonneg _)
    · have orig : (G.degree x:ℝ) ≤ D*s := le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact (Nat.cast_le.mpr (degree_le_of_le sub)).trans orig
  · have loss : ec G ≤ ec G' + (J:ℝ) := by exact_mod_cast isolate_loss G A
    apply loss.trans; apply add_le_add_right
    calc
      (J:ℝ) ≤ C*n*r := upper
      _ = (C*r)*n := by ring
      _ ≤ (ε*s)*n := mul_le_mul_of_nonneg_right rate (by positivity)
      _ = _ := by change _ = ε*((n:ℝ)*s); ring

/-- Sample a fixed square number of partners. Once `n` is large, even this
sample is the smaller of the two sets (the other one is the root neighborhood). -/
theorem partnerBound : PartnerBound := by
  obtain ⟨C,hC,inc⟩ := incidence_of_hereditary hereditaryBound
  intro D b hD hb
  obtain ⟨q,hq⟩ := exists_nat_gt (C*D/b)
  have qp : 0 < (q:ℝ) := (div_pos (mul_pos hC hD) hb).trans hq
  let K := q^2
  refine ⟨K,⌈((K:ℝ)/b)^2⌉₊,?_⟩
  intro V _ G free size trim x
  let n := Fintype.card V
  let s := Real.sqrt (n:ℝ)
  have sp : 0 < s := Real.sqrt_pos_of_pos (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩ : 0 < n))
  have room : (K:ℝ) ≤ b*s := by
    have h := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr size))
    linarith only [(div_le_iff₀ hb).mp h]
  let P := partners G (b*s)
  let A := N G x
  by_contra! many
  change K < (N P x).card at many
  obtain ⟨S,hS,cardS⟩ := exists_subset_card_eq many.le
  have kr : (S.card:ℝ) = (q:ℝ)^2 := by exact_mod_cast cardS
  have sr : Real.sqrt (S.card:ℝ) = (q:ℝ) := by rw [kr,Real.sqrt_sq qp.le]
  have big (y : V) (hy : y ∈ S) : b*s ≤ (cg G x y:ℝ) := (memN.mp (hS hy)).2
  have side : S.card ≤ A.card := by
    obtain ⟨y,hy⟩ : S.Nonempty := card_pos.mp (by rw [cardS]; dsimp only [K]; exact Nat.pow_pos (by exact_mod_cast qp))
    rw [cardS]; exact Nat.cast_le.mp ((room.trans (big y hy)).trans (Nat.cast_le.mpr (cg_le_deg G x y)))
  have lo : (S.card:ℝ)*(b*s) ≤ ((pairs G.Adj S A).card:ℝ) := by
    change _ ≤ ((pairs G.Adj S (N G x)).card:ℝ); rw [inc_neighbors,Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S) (fun y hy => big y hy)
  have up := inc G free S A side
  rw [sr] at up; rw [kr] at lo
  have h := lo.trans (up.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (trim x) hC.le) qp.le))
  have contra := mul_lt_mul_of_pos_right ((div_lt_iff₀ hb).mp hq) (mul_pos qp sp)
  change (q:ℝ)^2*(b*s) ≤ C*(D*s)*q at h
  linarith only [contra,h]

end
end E713
