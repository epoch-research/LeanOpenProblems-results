import Submission.Erdos571.DualSmallRoute

/-! Lower census before the light-fibre tests. Count clean routes directly:
at each extension charge the previously seen vertices and the marked stars
of the previously seen marks. Only the true-side initial vertices are used. -/
namespace E571Work.Dual.Small
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] (H : Host V M)

def trueSide : Finset V := univ.filter (fun x ↦ H.side x = true)

lemma side_count {d K : ℝ} (hd : 0 < d) (hr : Regular H d K) :
    nV V ≤ (K+1) * (trueSide H).card := by
  let T := trueSide H
  let F := univ.filter (fun x ↦ ¬ H.side x = true)
  have deg (S : Finset V) (x : V) (h : ∀ y, H.G.Adj x y → y ∈ S) :
      (H.G.degree x : ℝ) = ∑ y ∈ S, if H.G.Adj x y then (1:ℝ) else 0 := by
    rw [sum_boole]; apply Nat.cast_inj.mpr
    change (H.G.neighborFinset x).card = _; congr 1; ext y
    simp only [H.G.mem_neighborFinset, mem_filter]; exact ⟨fun ha ↦ ⟨h y ha,ha⟩,And.right⟩
  have hFT (x) (hx : x ∈ F) (y) (ha : H.G.Adj x y) : y ∈ T := by
    have hx' := (mem_filter.mp hx).2; have hne := H.proper ha
    apply mem_filter.mpr; exact ⟨mem_univ _,by cases hxv : H.side x <;> cases hyv : H.side y <;> simp_all⟩
  have hTF (y) (hy : y ∈ T) (x) (ha : H.G.Adj y x) : x ∈ F := by
    have hy' := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,fun hx ↦ H.proper ha (hy'.trans hx.symm)⟩
  have edge : (∑ x ∈ F, (H.G.degree x : ℝ)) = ∑ y ∈ T, (H.G.degree y : ℝ) := calc
    _ = ∑ x ∈ F, ∑ y ∈ T, if H.G.Adj x y then (1:ℝ) else 0 := sum_congr rfl fun x hx ↦ deg T x (hFT x hx)
    _ = ∑ y ∈ T, ∑ x ∈ F, if H.G.Adj y x then (1:ℝ) else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [H.G.adj_comm x y]
    _ = _ := sum_congr rfl fun y hy ↦ (deg F y (hTF y hy)).symm
  have hle : (F.card : ℝ)*d ≤ (T.card * K)*d := calc
    _ = ∑ _x ∈ F, d := by simp
    _ ≤ _ := sum_le_sum (fun x _ ↦ (hr x).1)
    _ = _ := edge
    _ ≤ ∑ _y ∈ T, K*d := sum_le_sum (fun y _ ↦ (hr y).2)
    _ = _ := by simp [mul_assoc]
  have hs := (mul_le_mul_iff_left₀ hd).mp hle
  have hn : T.card + F.card = Fintype.card V := card_filter_add_card_filter_not _
  change (Fintype.card V : ℝ) ≤ (K+1)*T.card
  rw [← hn, Nat.cast_add]; linarith

/-- Clean paths including their required initial side. -/
def clean (n : ℕ) : Finset (Route V n) := univ.filter (fun p ↦ goodRoute H p ∧ H.side (p 0) = true)
lemma mem_clean {n : ℕ} {p : Route V n} : p ∈ clean H n ↔ goodRoute H p ∧ H.side (p 0) = true := by simp [clean]

omit [Fintype V] in
private lemma chop_good {t : ℕ} {p : Route V (t+1)} (hp : goodRoute H p) : goodRoute H (chop p) :=
  ⟨chop_adj hp.1,hp.2.1.comp (Fin.castSucc_injective _), fun _ _ hij ↦ hp.2.2 ((Fin.castSucc_injective _).ne hij)⟩

private def blocked {t : ℕ} (p : Route V t) : Finset V := univ.image p ∪
  univ.biUnion (fun i ↦ (lab H p i).biUnion (fun c ↦ univ.filter (fun y ↦
    H.G.Adj (p (Fin.last t)) y ∧ c ∈ H.marks (p (Fin.last t)) y)))

private lemma blocked_le {t b B : ℕ} (hb : Bounded H b B) (p : Route V t) (hp : adjRoute H p) :
    (blocked H p).card ≤ (t+1) + t*(b*B) := by
  let star (c : M) := univ.filter (fun y ↦ H.G.Adj (p (Fin.last t)) y ∧ c ∈ H.marks (p (Fin.last t)) y)
  have hc (i : Fin t) : ((lab H p i).biUnion star).card ≤ b*B := calc
    _ ≤ ∑ c ∈ lab H p i, (star c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ lab H p i, B := sum_le_sum fun c _ ↦ hb.2 _ c
    _ = (lab H p i).card * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hb.1 _ _ (hp i))
  apply (card_union_le _ _).trans; apply add_le_add
  · exact card_image_le.trans_eq (by simp)
  · apply card_biUnion_le.trans; simpa using sum_le_sum (s := univ) (fun i _ ↦ hc i)

/-- An allowable last step extends a clean route without changing its start. -/
private lemma append_clean {t : ℕ} {p : Route V t} (hp : p ∈ clean H t) {y : V}
    (ha : H.G.Adj (p (Fin.last t)) y) (hy : y ∉ blocked H p) :
    (Fin.snoc p y : Route V (t+1)) ∈ clean H (t+1) := by
  obtain ⟨⟨hadj,hi,hpair⟩,hside⟩ := (mem_clean H).mp hp
  have hfresh : y ∉ Set.range p := by
    rintro ⟨i,rfl⟩; exact hy (mem_union_left _ (mem_image_of_mem p (mem_univ i)))
  have hdis (i : Fin t) : Disjoint (lab H p i) (H.marks (p (Fin.last t)) y) := by
    apply disjoint_left.mpr; intro c hc hc'
    exact hy (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨c,hc,mem_filter.mpr ⟨mem_univ _,ha,hc'⟩⟩⟩))
  have old (i : Fin t) : lab H (Fin.snoc p y : Route V (t+1)) i.castSucc = lab H p i := by
    simp only [lab,Fin.succ_castSucc,Fin.snoc_castSucc]
  have last : lab H (Fin.snoc p y : Route V (t+1)) (Fin.last t) = H.marks (p (Fin.last t)) y := by simp [lab]
  apply (mem_clean H).mpr
  refine ⟨⟨?_,Fin.snoc_injective_of_injective hi hfresh,?_⟩,by simpa using hside⟩
  · intro i; cases i using Fin.lastCases with
    | last => simpa using ha
    | cast i => simpa only [Fin.succ_castSucc,Fin.snoc_castSucc] using hadj i
  · intro i j hij; cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (hij rfl).elim
    · simpa only [old,last] using (hdis _).symm
    · simpa only [old,last] using hdis _
    · simpa only [old] using hpair (fun he ↦ hij (congrArg Fin.castSucc he))

/-- A single absolute exclusion budget valid for all prefixes of length `< m`. -/
def budget (m b B : ℕ) : ℕ := (m+1)*(1+b*B)

lemma clean_lower {m b B : ℕ} (hb : Bounded H b B) {d K : ℝ} (hr : Regular H d K)
    (hd : 2*(budget m b B : ℝ) ≤ d) :
    ((trueSide H).card : ℝ) * (d/2)^m ≤ (clean H m).card := by
  have hd₀ : 0 ≤ d/2 := by
    have : 0 ≤ (budget m b B : ℝ) := by positivity
    linarith
  suffices aux : ∀ t ≤ m, ((trueSide H).card : ℝ) * (d/2)^t ≤ (clean H t).card from aux m le_rfl
  intro t; induction t with
  | zero =>
    intro _; simp only [pow_zero,mul_one]; apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun x _ ↦ x)
    · intro x hx; apply (mem_clean H).mpr
      exact ⟨⟨fun i ↦ i.elim0,fun i j _ ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega),
        fun i ↦ i.elim0⟩,(mem_filter.mp hx).2⟩
    · intro x _ y _ he; exact congrFun he 0
  | succ t ih =>
    intro ht
    let S := clean H (t+1)
    have hmap (p) (hp : p ∈ S) : chop p ∈ clean H t := by
      obtain ⟨hg,hs⟩ := (mem_clean H).mp hp; exact (mem_clean H).mpr ⟨chop_good H hg,hs⟩
    have hc (q : Route V t) (hq : q ∈ clean H t) : d/2 ≤ ((S.filter (fun p ↦ chop p = q)).card : ℝ) := by
      let N := H.G.neighborFinset (q (Fin.last t)); let Z := blocked H q
      have hz : Z.card ≤ budget m b B := (blocked_le H hb q ((mem_clean H).mp hq).1.1).trans (by
        unfold budget; rw [Nat.mul_add,Nat.mul_one]; gcongr <;> omega)
      have hrem := card_sdiff_add_card_inter N Z
      have h₁ : (N ∩ Z).card ≤ budget m b B := (card_le_card inter_subset_right).trans hz
      have h₂ : d ≤ (N.card : ℝ) := (hr _).1
      have h₃ : ((N \ Z).card : ℝ) + (N ∩ Z).card = N.card := by exact_mod_cast hrem
      have h₄ : ((N ∩ Z).card : ℝ) ≤ budget m b B := by exact_mod_cast h₁
      apply le_trans (show d/2 ≤ ((N \ Z).card : ℝ) by linarith) _
      apply Nat.cast_le.mpr; apply card_le_card_of_injOn (fun y : V ↦ (Fin.snoc q y : Route V (t+1)))
      · intro y hy; obtain ⟨hN,hZ⟩ := mem_sdiff.mp hy
        exact mem_filter.mpr ⟨append_clean H hq ((H.G.mem_neighborFinset _ _).mp hN) hZ,
          by funext i; simp [chop]⟩
      · exact (Fin.snoc_right_injective (α := fun _ : Fin (t+2) ↦ V) q).injOn
    rw [pow_succ,← mul_assoc]
    calc _ ≤ ((clean H t).card : ℝ)*(d/2) := mul_le_mul_of_nonneg_right (ih (by omega)) hd₀
         _ = ∑ _q ∈ clean H t, d/2 := by simp
         _ ≤ _ := sum_le_sum hc
         _ = _ := (real_fibres S (clean H t) chop hmap).symm

end
end E571Work.Dual.Small
