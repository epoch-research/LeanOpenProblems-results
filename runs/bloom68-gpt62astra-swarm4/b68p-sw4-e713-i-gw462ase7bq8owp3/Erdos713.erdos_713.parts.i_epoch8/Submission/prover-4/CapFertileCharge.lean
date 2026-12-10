import Submission.CapGraft

/-! Center-first counting and the finite marked-flag charge for nonfertile wedges. -/
namespace Cap713.Sample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Unnormalized sum over ordered root pairs. The diagonal code is zero. -/
def rootWeight (G : Graph n) (R : Fin n → Fin n → Prop) : ℝ :=
  ∑ p, ∑ q, if R p q then (code G p q : ℝ) else 0

def oneIf (P : Prop) : ℝ := if P then 1 else 0

def wedgeSum (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ p, ∑ q, ∑ l ∈ pool G p q, f p q l

lemma pool_iff_center (G : Graph n) (p q l : Fin n) :
    l ∈ pool G p q ↔ p ∈ G.neighborFinset l ∧ q ∈ G.neighborFinset l := by
  simp [pool, G.adj_comm l]

lemma sum_oneIf {α : Type*} (S : Finset α) (P : α → Prop) :
    ∑ x ∈ S, oneIf (P x) = size (S.filter P) := by simp [oneIf,size]

lemma wedge_center (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) : wedgeSum G f =
    ∑ l, ∑ p ∈ G.neighborFinset l, ∑ q ∈ G.neighborFinset l, f p q l := by
  have aux (S : Finset (Fin n)) (g : Fin n → ℝ) :
      (∑ i, if i ∈ S then g i else 0) = ∑ i ∈ S, g i := by rw [sum_ite_mem,univ_inter]
  unfold wedgeSum
  calc
    _ = ∑ p, ∑ q, ∑ l, if l ∈ pool G p q then f p q l else 0 := by simp only [aux]
    _ = ∑ p, ∑ l, ∑ q, if l ∈ pool G p q then f p q l else 0 := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by rw [sum_comm]; simp_rw [pool_iff_center,ite_and,← ite_sum_zero,aux]

lemma wedgeSum_add (G : Graph n) (f g : Fin n → Fin n → Fin n → ℝ) :
    wedgeSum G (fun p q l => f p q l + g p q l) = wedgeSum G f + wedgeSum G g := by
  simp [wedgeSum,sum_add_distrib]

lemma wedgeSum_le {G : Graph n} {f g : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ p q l, l ∈ pool G p q → f p q l ≤ g p q l) : wedgeSum G f ≤ wedgeSum G g :=
  sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun l hl => h p q l hl

lemma rootWeight_eq_wedge (G : Graph n) (R : Fin n → Fin n → Prop) :
    rootWeight G R = wedgeSum G (fun p q _ => oneIf (p ≠ q ∧ R p q)) := by
  unfold rootWeight wedgeSum; refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases he : p = q <;> by_cases h : R p q <;> simp [code,oneIf,he,h]

lemma all_rootWeight_le_sq (G : Graph n) (D : ℝ) (hD : ∀ v, (G.degree v : ℝ) ≤ D) :
    rootWeight G (fun _ _ => True) ≤ n * D^2 := by
  rw [rootWeight_eq_wedge,wedge_center]
  calc
    _ ≤ ∑ l : Fin n, ∑ _p ∈ G.neighborFinset l, ∑ _q ∈ G.neighborFinset l, (1:ℝ) := by
      gcongr with l hl p hp q hq; unfold oneIf; split <;> norm_num
    _ = ∑ l : Fin n, (G.degree l : ℝ)^2 := by simp [sq]
    _ ≤ ∑ _l : Fin n, D^2 := sum_le_sum fun l _ => by gcongr; exact hD l
    _ = _ := by simp

/-- Other neighbors excluding the flag's own endpoint; the diagonal is not charged. -/
def poorFlag (G : Graph n) (p l : Fin n) :=
  (G.neighborFinset l).filter fun r => p ≠ r ∧ code G p r ≤ 2

def richAux (G : Graph n) (p q l : Fin n) :=
  (G.neighborFinset l).filter fun r => 3 ≤ code G p r ∧ 3 ≤ code G q r

def Fertile (G : Graph n) (p q l : Fin n) : Prop := G.degree l ≤ 2*(richAux G p q l).card

def Marked (G : Graph n) (p l : Fin n) : Prop := G.degree l ≤ 8*(poorFlag G p l).card

lemma marked_of_nonfertile {G : Graph n} {p q l : Fin n} (hd : 8 ≤ G.degree l)
    (h : ¬ Fertile G p q l) : Marked G p l ∨ Marked G q l := by
  classical
  let A := richAux G p q l
  let B := poorFlag G p l
  let C := poorFlag G q l
  have hsub : G.neighborFinset l ⊆ ((A ∪ B) ∪ C) ∪ {p,q} := by
    intro r hr
    by_cases he : r = p
    · simp [he]
    by_cases hf : r = q
    · simp [hf]
    by_cases hp : code G p r ≤ 2
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,Ne.symm he,hp⟩)))
    by_cases hq : code G q r ≤ 2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,Ne.symm hf,hq⟩))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,by omega,by omega⟩)))
  have hc := card_le_card hsub
  have h₁ := card_union_le ((A ∪ B) ∪ C) {p,q}
  have h₂ := card_union_le (A ∪ B) C
  have h₃ := card_union_le A B
  have h₄ : ({p,q} : Finset _).card ≤ 2 := card_le_two
  change 8 ≤ (G.neighborFinset l).card at hd
  change ¬ (G.neighborFinset l).card ≤ 2*A.card at h
  change (G.neighborFinset l).card ≤ 8*B.card ∨ (G.neighborFinset l).card ≤ 8*C.card
  omega

lemma poorFlag_sum (G : Graph n) :
    (∑ l, ∑ p ∈ G.neighborFinset l, size (poorFlag G p l)) = rootWeight G (fun p q => code G p q ≤ 2) := by
  rw [rootWeight_eq_wedge,wedge_center]; simp_rw [sum_oneIf]; congr! 4 with l hl p hp; ext; simp [poorFlag]

/-- Exact finite charge: all nonfertile wedges at positive-degree centers cost at most
sixteen times the off-diagonal poor weight. The degree hypothesis absorbs the two
excluded endpoints. -/
theorem nonfertile_charge (G : Graph n) (hd : ∀ l, 0 < G.degree l → 8 ≤ G.degree l) :
    wedgeSum G (fun p q l => oneIf (¬ Fertile G p q l)) ≤ 16 * rootWeight G (fun p q => code G p q ≤ 2) := by
  rw [wedge_center,← poorFlag_sum,Finset.mul_sum]
  apply sum_le_sum; intro l _
  let U := G.neighborFinset l
  let f (p : Fin n) := oneIf (Marked G p l)
  have hpoint {p q : Fin n} (hp : p ∈ U) : oneIf (¬ Fertile G p q l) ≤ f p + f q := by
    have hpos : 0 < G.degree l := card_pos.mpr ⟨p,hp⟩
    by_cases h : Fertile G p q l
    · dsimp [f,oneIf]; simp only [h,not_true_eq_false,if_false]; positivity
    obtain h'|h' := marked_of_nonfertile (hd l hpos) h <;> dsimp [f,oneIf] <;> simp only [h,h',not_false_eq_true,if_true] <;> split <;> norm_num
  have hf (p : Fin n) : size U * f p ≤ 8 * size (poorFlag G p l) := by
    by_cases h : Marked G p l
    · simp only [f,oneIf,h,if_true,mul_one,size]; exact_mod_cast (show U.card ≤ 8*(poorFlag G p l).card from h)
    · simp [f,oneIf,h,size_nonneg]
  have hb : (∑ p ∈ U, ∑ _q ∈ U, f p) ≤ 8 * ∑ p ∈ U, size (poorFlag G p l) := by
    simp only [sum_const,nsmul_eq_mul,Finset.mul_sum]; exact sum_le_sum fun p _ => hf p
  calc
    _ ≤ ∑ p ∈ U, ∑ q ∈ U, (f p + f q) := sum_le_sum fun _ hp => sum_le_sum fun _ _ => hpoint hp
    _ = (∑ p ∈ U, ∑ _q ∈ U, f p) + (∑ q ∈ U, ∑ _p ∈ U, f q) := by
      simp_rw [sum_add_distrib]; congr 1; exact sum_comm
    _ ≤ _ := by change _ ≤ 16 * ∑ p ∈ U, _; linarith

end
end Cap713.Sample
