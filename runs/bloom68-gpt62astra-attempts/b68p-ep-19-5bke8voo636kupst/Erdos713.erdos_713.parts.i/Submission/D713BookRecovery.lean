import Submission.D713BookModal
import Submission.D713BookBlocks

/-! Quantitative recovery of the clone groups and all complete blocks between them. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
open SimpleGraph Finset
open scoped Classical
namespace D713.BookBounds
noncomputable def vertexConst (k : ℕ) : ℝ := 8 + 8*k*(8*alpha k+1)
noncomputable def edgeConst (k : ℕ) : ℝ := alpha k * vertexConst k + (2+k)

namespace Modal
variable {n k M : ℕ} {G : SimpleGraph (Fin n)} (P : Modal G k M)

/-- Total degree on a vertex set is bounded by its bulk term and the global noise. -/
theorem degree_on (hk : 0 < k) (hM : 2*(2*k-1)+2 ≤ M) (hf : (bookCount k).Free G) (hc : CleanAt G M)
    (A : Finset (Fin n)) : ∑ v ∈ A, ((nbr G v).card:ℝ) ≤ alpha k * (A.card * radius n) + P.total := by
  have h (v) : ((nbr G v).card:ℝ) ≤ alpha k * radius n + P.noise v := by
    have hd : ((nbr G v).card:ℝ) ≤ mass G k M v := by exact_mod_cast (mass_range hk hM hf hc v).1
    unfold noise; linarith [le_abs_self ((mass G k M v:ℝ)-alpha k*radius n), (Nat.cast_nonneg (P.missed v).card : (0:ℝ) ≤ _)]
  have h₁ := sum_le_sum (s := A) fun v _ ↦ h v
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  apply h₁.trans; apply add_le_add (le_of_eq (by ring)) (sum_le_univ_sum_of_nonneg P.noise_nn)

theorem outside_typical : (P.typicalᶜ.card:ℝ) * radius n ≤ 8*P.total := by
  have h (v) (hv : v ∈ P.typicalᶜ) : radius n/8 ≤ P.noise v := le_of_lt (lt_of_not_ge (fun h ↦ (mem_compl.mp hv) (P.mem_typical.mpr h)))
  have h₁ := (sum_le_sum (s := P.typicalᶜ) h).trans (sum_le_univ_sum_of_nonneg P.noise_nn)
  simp only [sum_const,nsmul_eq_mul] at h₁; unfold total; linarith

/-- Atypical members of modal sets are charged at most `2k` times per incidence. -/
theorem outside_core (hn : 0 < n) (hk : 0 < k) (hM : 2*(2*k-1)+2 ≤ M) (hf : (bookCount k).Free G) (hc : CleanAt G M) :
    (P.coreᶜ.card:ℝ) * radius n ≤ vertexConst k * P.total := by
  classical
  let L w := P.typical.filter fun v ↦ w ∈ P.T v
  have fibre (w) : ((L w).card:ℝ)*radius n ≤ 8*k*(nbr G w).card := by
    let R v x := x ∈ P.U v
    have ab (v) (hv : v ∈ L w) : (nbr G w).bipartiteAbove R v = P.U v := by
      ext x; rw [mem_bipartiteAbove]; exact ⟨And.right,fun hx ↦ ⟨mem_nbr.mpr (P.sees (mem_filter.mp hv).2 hx).1,hx⟩⟩
    have bl {x} (hx : x ∈ nbr G w) : ((L w).bipartiteBelow R x).card ≤ 2*k := by
      have sub : (L w).bipartiteBelow R x ⊆ label G M w x := by
        intro v hv; obtain ⟨hv,hx⟩ := mem_filter.mp hv; exact (P.sees (mem_filter.mp hv).2 hx).2
      have := label_budget hM hf hc (mem_nbr.mp hx); have := card_le_card sub; omega
    have count : ∑ v ∈ L w, (P.U v).card ≤ (nbr G w).card*(2*k) := calc
      _ = ∑ v ∈ L w, ((nbr G w).bipartiteAbove R v).card := sum_congr rfl fun v hv ↦ by rw [ab v hv]
      _ = ∑ x ∈ nbr G w, ((L w).bipartiteBelow R x).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
      _ ≤ ∑ _ ∈ nbr G w, (2*k) := sum_le_sum fun _ ↦ bl
      _ = _ := by simp
    have hh : ∑ v ∈ L w, ((P.U v).card:ℝ) ≤ (nbr G w).card*(2*(k:ℝ)) := by exact_mod_cast count
    have hh' := sum_le_sum (s := L w) fun v hv ↦ (P.typical_data hn hk hM hf hc (mem_filter.mp hv).1).1
    simp only [sum_const,nsmul_eq_mul] at hh'; linarith
  have sub : P.coreᶜ ⊆ P.typicalᶜ ∪ P.typicalᶜ.biUnion L := by
    intro v hv; apply mem_union.mpr; by_cases h : v ∈ P.typical
    · right; have hs : ¬P.T v ⊆ P.typical := fun hs ↦ mem_compl.mp hv (P.mem_core.mpr ⟨h,hs⟩)
      obtain ⟨w,hw,hw'⟩ := not_subset.mp hs
      exact mem_biUnion.mpr ⟨w,mem_compl.mpr hw',mem_filter.mpr ⟨h,hw⟩⟩
    · left; exact mem_compl.mpr h
  have nn := radius_pos hn
  have hcard := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  have hcard' : (P.coreᶜ.card:ℝ) ≤ P.typicalᶜ.card + ∑ w ∈ P.typicalᶜ, ((L w).card:ℝ) := by exact_mod_cast hcard
  have deg := P.degree_on hk hM hf hc P.typicalᶜ
  have hsum := sum_le_sum (s := P.typicalᶜ) fun w _ ↦ fibre w
  simp only [← sum_mul,← mul_sum] at hsum
  have h₀ := P.outside_typical
  have hα : 0 ≤ alpha k := by unfold alpha; positivity
  calc _ ≤ (P.typicalᶜ.card + ∑ w ∈ P.typicalᶜ, ((L w).card:ℝ))*radius n := mul_le_mul_of_nonneg_right hcard' nn.le
       _ ≤ 8*P.total + 8*k*(alpha k*(8*P.total) + P.total) := by
         rw [add_mul]; apply add_le_add h₀; apply hsum.trans
         apply mul_le_mul_of_nonneg_left _ (by positivity); apply deg.trans
         exact add_le_add (mul_le_mul_of_nonneg_left h₀ hα) le_rfl
       _ = _ := by unfold vertexConst; ring

/-- Finite stability: only `O_k(total/√n)` vertices and `O_k(total)` edges are missed. -/
theorem recover (hn : 0 < n) (hk : 0 < k) (hM : 2*(2*k-1)+2 ≤ M) (hrM : (M:ℝ) ≤ radius n/4)
    (hf : (bookCount k).Free G) (hc : CleanAt G M) :
    ∃ (m : ℕ) (Q : SimpleGraph (Fin m)), SquareFree Q ∧ blow Q k ⊑ G ∧ m*k ≤ n ∧ k^2*Q.edgeFinset.card ≤ G.edgeFinset.card ∧
      (n-m*k:ℕ)*radius n ≤ vertexConst k * P.total ∧
      (G.edgeFinset.card:ℝ) ≤ (k^2*Q.edgeFinset.card:ℕ) + edgeConst k * P.total := by
  classical
  have closed {v} (hv : v ∈ P.core) {w} (hw : w ∈ P.T v) := P.core_closed hn hk hM hrM hf hc hv hw
  obtain ⟨m,Q,F,hcard,embed,hle,he,full⟩ := full_blocks hk G P.core P.T
    (fun _ hv ↦ (P.typical_data hn hk hM hf hc (P.mem_core.mp hv).1).2.2.2)
    (fun _ hv ↦ (P.typical_data hn hk hM hf hc (P.mem_core.mp hv).1).2.2.1) (fun _ hv _ hw ↦ closed hv hw)
  have out := P.outside_core hn hk hM hf hc
  have hnk : m*k ≤ n := hcard ▸ card_finset_fin_le P.core
  refine ⟨m,Q,squareFree_of_blow hk Q hf embed,embed,hnk,he ▸ card_le_card (edgeFinset_mono hle),?_,?_⟩
  · simpa only [card_compl,Fintype.card_fin,← hcard] using out
  let B v := if v ∈ P.core then P.missed v ∪ (P.missed v).biUnion P.T else nbr G v
  have cover (v x) (h : G.Adj v x) : F.Adj v x ∨ x ∈ B v ∨ v ∈ B x := by
    by_cases hv : v ∈ P.core
    case neg => exact Or.inr (Or.inl (by simpa only [B,if_neg hv,mem_nbr] using h))
    by_cases hx : x ∈ P.core
    case neg => exact Or.inr (Or.inr (by simpa only [B,if_neg hx,mem_nbr] using h.symm))
    by_cases xu : x ∈ P.U v
    case neg => exact Or.inr (Or.inl (by simp only [B,if_pos hv]; exact mem_union_left _ (mem_sdiff.mpr ⟨mem_nbr.mpr h,xu⟩)))
    by_cases fail : v ∈ (P.missed x).biUnion P.T
    case pos => exact Or.inr (Or.inr (by simp only [B,if_pos hx]; exact mem_union_right _ fail))
    left; apply full v hv x hx
    intro a ha b hb
    have ha' : a ∈ P.U x := by
      by_contra hnot
      have ham : a ∈ P.missed x := mem_sdiff.mpr ⟨mem_nbr.mpr (P.sees ha xu).1.symm,hnot⟩
      apply fail; apply mem_biUnion.mpr; refine ⟨a,ham,?_⟩
      rw [(closed hv ha).2]; exact (P.typical_data hn hk hM hf hc (P.mem_core.mp hv).1).2.2.1
    exact (P.sees hb ha').1.symm
  have per (v) : ((B v).card:ℝ) ≤ (if v ∈ P.coreᶜ then ((nbr G v).card:ℝ) else 0) + (1+k)*P.noise v := by
    have q (v) : ((P.missed v).card:ℝ) ≤ P.noise v := le_add_of_nonneg_left (abs_nonneg _)
    by_cases hv : v ∈ P.core
    · have hU : ((P.missed v).biUnion P.T).card ≤ (P.missed v).card*k := card_biUnion_le_card_mul _ _ _ fun a _ ↦ P.size a
      have h₁ := (card_union_le (P.missed v) ((P.missed v).biUnion P.T)).trans (Nat.add_le_add_left hU _)
      simp only [B,if_pos hv,mem_compl,hv,not_true_eq_false,if_false,zero_add]
      have h₂ := (Nat.cast_le (α := ℝ)).mpr h₁
      push_cast at h₂
      nlinarith only [h₂,mul_le_mul_of_nonneg_left (q v) (show 0 ≤ 1+(k:ℝ) by positivity)]
    · simp only [B,if_neg hv,mem_compl,hv,not_false_eq_true,if_true,le_add_iff_nonneg_right]
      exact mul_nonneg (by positivity) (P.noise_nn v)
  have hB := sum_le_sum (s := univ) fun v _ ↦ per v
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter] at hB
  have hE : (G.edgeFinset.card:ℝ) ≤ F.edgeFinset.card + ∑ v, ((B v).card:ℝ) := by exact_mod_cast edge_charge G F B cover
  rw [he] at hE
  have deg := P.degree_on hk hM hf hc P.coreᶜ
  have hα : 0 ≤ alpha k := by dsimp [alpha]; positivity
  unfold edgeConst
  change _ ≤ _ + (1+k)*P.total at hB
  nlinarith only [hE,hB,deg,mul_le_mul_of_nonneg_left out hα]

end Modal
end D713.BookBounds
