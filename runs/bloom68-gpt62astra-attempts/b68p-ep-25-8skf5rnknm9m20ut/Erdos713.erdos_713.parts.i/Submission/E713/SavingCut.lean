import Submission.E713.MildRegular
import Submission.E713.Interface

/-! # Keeping large ordinary codegrees in a cut

We average over all subsets of the *same* host. Each ordered length-two path
has its two endpoints in the point side and its center outside in exactly an
eighth of the cuts. The low-retention test is relative to the *original* pair.
-/
namespace E713.SavingProof
open Finset SimpleGraph MildProof
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

private def exposed (G : SimpleGraph V) (s : Finset V) (P : V × V) :=
  if P.1 ∈ s ∧ P.2 ∈ s then ((both G.Adj P.1 P.2).filter (· ∉ s)).card else 0

private lemma exposure {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (P : s × s) :
    exposed G s (P.1.val,P.2.val) = code (cutRel G s sᶜ) P := by
  simp only [exposed,P.1.property,P.2.property,and_self,if_true,code,both,cutRel]
  rw [card_filter,card_filter,sum_filter,← sum_subtype sᶜ (fun _ ↦ Iff.rfl) (fun i : Fin n ↦ if G.Adj P.1.val i ∧ G.Adj P.2.val i then 1 else 0)]
  rw [← sum_ite_mem_eq sᶜ]; simp only [mem_compl,ite_and]; apply sum_congr rfl; intro y _; split_ifs <;> rfl

private lemma three_labels {n : ℕ} (hn : 3 ≤ n) {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    8 * (univ.filter fun s : Finset (Fin n) ↦ (x ∈ s ∧ y ∈ s) ∧ z ∉ s).card = 2^n := by
  have he : (univ.filter fun s : Finset (Fin n) ↦ (x ∈ s ∧ y ∈ s) ∧ z ∉ s) = Icc {x,y} {z}ᶜ := by
    ext s; simp only [mem_filter,mem_univ,true_and,mem_Icc]
    simp [insert_subset_iff,singleton_subset_iff,and_assoc]
  have hs : ({x,y} : Finset (Fin n)) ⊆ {z}ᶜ := by simp [Ne.symm hxz,Ne.symm hyz]
  rw [he,card_Icc_finset hs,card_compl]; simp only [card_singleton,Fintype.card_fin,card_pair hxy]
  rw [show n-1-2 = n-3 by omega,show (8:ℕ) = 2^3 by decide,← pow_add]; congr 1; omega

private lemma average {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n) (P : Fin n × Fin n) (hne : P.1 ≠ P.2) :
    ∑ s, 8 * exposed G s P = 2^n * cn G P.1 P.2 := by
  let N := both G.Adj P.1 P.2
  have he (s) : exposed G s P = ∑ z ∈ N, if (P.1 ∈ s ∧ P.2 ∈ s) ∧ z ∉ s then 1 else 0 := by
    simp only [exposed,N,card_filter,ite_and,sum_ite_irrel,sum_const_zero]; congr!
  have eq : cn G P.1 P.2 = N.card := by rw [cn,if_neg hne]; congr 1; ext; simp [N,both]
  simp only [he,mul_sum]; rw [sum_comm,eq]
  calc
    _ = ∑ _z ∈ N, 2^n := by
      apply sum_congr rfl; intro z hz; rw [← mul_sum,← card_filter]
      have hh := (mem_filter.mp hz).2
      exact three_labels hn hne hh.1.ne hh.2.ne
    _ = _ := by simp [mul_comm]

/-- A disjoint cut and a single positive opposite-side layer, from any nonempty
ordinary tail. No degree or forbidden-copy assumption is needed here. -/
theorem cut_layer {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n) {T : ℝ} (ht : 0 < tail G T) :
    ∃ (s t : Finset (Fin n)) (k : ℕ), Disjoint s t ∧ 0 < k ∧ k ≤ n ∧
      T ≤ 32*(k : ℝ) ∧ tail G T ≤ 16*levels n*mass (cutRel G s t) k := by
  let H := (univ : Finset (Fin n)).offDiag.filter fun P ↦ T ≤ (cn G P.1 P.2 : ℝ)
  let keep := fun s ↦ ∑ P ∈ H, exposed G s P
  have htail : tail G T = ∑ P ∈ H, cn G P.1 P.2 := by
    rw [← sum_ite_mem_eq H,Fintype.sum_prod_type]; unfold tail; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    by_cases h : x = y <;> simp [H,h,cn]
  have hav : ∑ s, 8*keep s = 2^n * tail G T := by
    simp only [keep,mul_sum]; rw [sum_comm,htail,mul_sum]; apply sum_congr rfl; intro P hP
    exact average G hn P (mem_offDiag.mp (mem_filter.mp hP).1).2.2
  obtain ⟨s,_,hm⟩ := exists_max_image univ keep univ_nonempty
  have htot : tail G T ≤ 8*keep s := by
    apply Nat.le_of_mul_le_mul_left (c := 2^n) _ (by positivity)
    rw [← hav]; simpa [Fintype.card_finset] using sum_le_sum (s := univ) fun t ht ↦ Nat.mul_le_mul_left 8 (hm t ht)
  let good := H.filter fun P ↦ cn G P.1 P.2 ≤ 16*exposed G s P
  have hdec : 16*keep s ≤ tail G T + 16*∑ P ∈ good, exposed G s P := by
    rw [htail]; simp only [keep,good,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro P _; split_ifs <;> omega
  have hretain : tail G T ≤ 16*∑ P ∈ good, exposed G s P := by omega
  obtain ⟨k,hk,hkn,hdy⟩ := select_band good (exposed G s) (exposed G s) (by omega : 0 < n)
    (fun P _ ↦ by unfold exposed; split; exact (card_le_univ _).trans (by simp); omega) (fun _ _ ↦ id)
  let B := good.filter fun P ↦ band k (exposed G s P)
  have hband : tail G T ≤ 16*levels n*(∑ P ∈ B, exposed G s P) := hretain.trans ((Nat.mul_le_mul_left 16 hdy).trans_eq (by ring))
  have hB (P) (hp : P ∈ B) := mem_filter.mp hp
  have hmem (P) (hp : P ∈ B) : P.1 ∈ s ∧ P.2 ∈ s := by
    by_contra h; have := (hB P hp).2.1; simp [exposed,h,hk.not_ge] at this
  have bne : B.Nonempty := by by_contra h; rw [not_nonempty_iff_eq_empty.mp h] at hband; simp at hband; omega
  obtain ⟨P,hP⟩ := bne
  have hPg := mem_filter.mp (hB P hP).1
  refine ⟨s,sᶜ,k,disjoint_compl_right,hk,hkn,?_,hband.trans (Nat.mul_le_mul_left _ ?_)⟩
  · have htP := (mem_filter.mp hPg.1).2; apply htP.trans
    exact_mod_cast (show cn G P.1 P.2 ≤ 32*k by have := (hB P hP).2.2; omega)
  let f : (s × s) ↪ (Fin n × Fin n) := (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)
  let R := cutRel G s sᶜ
  have sub : B ⊆ (pool R k).map f := by
    intro Q hQ; obtain ⟨ha,hb⟩ := hmem Q hQ
    let U : s × s := (⟨Q.1,ha⟩,⟨Q.2,hb⟩)
    refine mem_map.mpr ⟨U,mem_pool.mpr ⟨?_,?_⟩,rfl⟩
    · exact fun he ↦ (mem_offDiag.mp (mem_filter.mp (mem_filter.mp (hB Q hQ).1).1).1).2.2 (congrArg Subtype.val he)
    · have eq : exposed G s Q = code R U := by convert! exposure G s U using 2
      rw [← eq]; exact (hB Q hQ).2
  calc
    _ ≤ ∑ P ∈ (pool R k).map f, exposed G s P := sum_le_sum_of_subset_of_nonneg sub (by simp)
    _ = _ := by rw [sum_map]; apply sum_congr rfl; intro U _; convert! exposure G s U using 2

end
end E713.SavingProof
