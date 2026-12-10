import Submission.StreamCore
import Submission.LDNumeric

/-! Far-tail estimate using deterministic counts on a row of the stream. -/
namespace Erdos66.Stream
open Finset Erdos66.SparseGraph Erdos66.SparseGraph.SelLaw Erdos66.ProductBernoulli
variable (C : Configuration)

namespace Configuration

/-- Unordered variable support of the two selectors in one representation. -/
def support (i j : ℕ) (z : ℕ × ℕ) : Finset Key := {C.key i z.1, C.key j z.2}

noncomputable def supports (i j n : ℕ) : Finset (Finset Key) :=
 (C.rawPairs i j n).image (C.support i j)

/-- Activated ordered representations in this pair of stages. -/
noncomputable def selectedRow (i j n : ℕ) (s : Finset Key) : Finset (ℕ × ℕ) :=
  (C.rawPairs i j n).filter fun z => C.support i j z ⊆ s

/-- The two orientations cannot be identified when the stages do not coincide. -/
lemma support_eq_iff {i j : ℕ} (hne : i ≠ j) (a b : ℕ × ℕ) :
    C.support i j a = C.support i j b ↔ C.pairKey i j a = C.pairKey i j b := by
  have hnn (x y : ℕ) : C.key i x ≠ C.key j y := fun he => hne (congrArg Key.stage he)
  constructor
  · intro h
    have h1 : C.key i a.1 ∈ C.support i j b := h ▸ mem_insert_self ..
    have h2 : C.key j a.2 ∈ C.support i j b := h ▸ mem_insert_of_mem (mem_singleton_self _)
    refine Prod.ext ?_ ?_
    · exact (mem_insert.mp h1).resolve_right (fun he => hnn _ _ (mem_singleton.mp he))
    · exact mem_singleton.mp ((mem_insert.mp h2).resolve_left (hnn _ _).symm)
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change C.key i a.1 = C.key i b.1 at h1
    change C.key j a.2 = C.key j b.2 at h2
    simp [support,h1,h2]

/-- Universal simple-graph linearity for distinct two-element supports. -/
lemma linear_of_card_two {V} [DecidableEq V] (E : Finset (Finset V))
    (h : ∀ e ∈ E, e.card ≤ 2) : SelLaw.Linear E id := by
  intro e he f hf hne
  change (e ∩ f).card ≤ 1
  by_contra! hbig
  have hle1 : e ∩ f ⊆ e := Finset.inter_subset_left
  have hle2 : e ∩ f ⊆ f := Finset.inter_subset_right
  have ha : e ∩ f = e := Finset.eq_of_subset_of_card_le hle1 (by have := h e he; omega)
  have hb : e ∩ f = f := Finset.eq_of_subset_of_card_le hle2 (by have := h f hf; omega)
  exact hne (ha.symm.trans hb)

lemma support_card_le_two (i j : ℕ) (z : ℕ × ℕ) : (C.support i j z).card ≤ 2 :=
  (Finset.card_insert_le ..).trans_eq (by simp)

/-- A simple-support count controls the number of actual representations via
the given bound on the fibers of the map to ordered keys. -/
lemma selectedRow_card_le {i j : ℕ} (hne : i ≠ j) (n W : ℕ) (sel : Finset Key)
    (hmult : ∀ κ ∈ C.edges i j n,
      ((C.rawPairs i j n).filter (fun z => C.pairKey i j z = κ)).card ≤ W) :
    (C.selectedRow i j n sel).card ≤
      (((C.supports i j n).filter fun e => e ⊆ sel).card) * W := by
  classical
  let S := C.rawPairs i j n
  let G := (C.supports i j n).filter (fun e => e ⊆ sel)
  let F (e : Finset Key) := S.filter fun z => C.support i j z = e
  have hsub : C.selectedRow i j n sel ⊆ G.biUnion F := by
    intro z hz
    obtain ⟨hS,hA⟩ := mem_filter.mp (show z ∈ S.filter _ from hz)
    exact Finset.mem_biUnion.mpr ⟨C.support i j z,mem_filter.mpr ⟨mem_image_of_mem _ hS,hA⟩,
      mem_filter.mpr ⟨hS,rfl⟩⟩
  have hc (e) (he : e ∈ G) : (F e).card ≤ W := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp (show e ∈ (C.supports i j n).filter _ from he)).1
    have hF : F (C.support i j z) = S.filter (fun x => C.pairKey i j x = C.pairKey i j z) := by
      ext; simp [F,C.support_eq_iff hne]
    rw [hF]
    exact hmult _ (mem_image_of_mem _ hz)
  calc _ ≤ _ := card_le_card hsub
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _e ∈ G, W := sum_le_sum hc
       _ = _ := by simp [G]

/-- Probability and degree information per ordered stage pair. The singleton
alternative in each of the two row bounds is essential when the earlier
summand lies fully inside the raw prefix of the later one. -/
theorem prob_far_row {i j : ℕ} (hne : i ≠ j) (n q W : ℕ) (U : Finset Key)
    (p : Key → ℝ) (hp : Legal p) {θl θr X : ℝ} (hθl : 0 ≤ θl) (hθr : 0 ≤ θr)
    (hq : 1 ≤ q) (hX : 2 ≤ X)
    (pl : ∀ z ∈ C.rawPairs i j n, p (C.key i z.1) ≤ θl)
    (pr : ∀ z ∈ C.rawPairs i j n, p (C.key j z.2) ≤ θr)
    (hc : ((C.rawPairs i j n).card : ℝ) * θl * θr ≤ (X^2)⁻¹)
    (hl : ∀ v, let l := ((C.rawPairs i j n).filter (fun z => C.key i z.1 = v)).card
      l ≤ 1 ∨ (l : ℝ) * θr ≤ (X^3)⁻¹)
    (hr : ∀ v, let r := ((C.rawPairs i j n).filter (fun z => C.key j z.2 = v)).card
      r ≤ 1 ∨ (r : ℝ) * θl ≤ (X^3)⁻¹)
    (hmult : ∀ κ ∈ C.edges i j n, ((C.rawPairs i j n).filter (fun z => C.pairKey i j z = κ)).card ≤ W)
    (hsize : 2*((n:ℝ)+1) ≤ X^q) :
    prob U p {sel | (4*q*q + q)*W < (C.selectedRow i j n sel).card} ≤ 3/(X^q)^2 := by
  classical
  let P := selLaw U p hp
  let G := C.supports i j n
  let S := C.rawPairs i j n
  have hnn (x y : ℕ) : C.key i x ≠ C.key j y := fun he => hne (congrArg Key.stage he)
  have har (e) (he : e ∈ G) : e.card ≤ 2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact C.support_card_le_two ..
  have hGsize : G.card ≤ S.card := Finset.card_image_le
  have hSsize : S.card ≤ n+1 := by
    calc _ ≤ (antidiagonal n).card := Finset.card_filter_le _ _
         _ = _ := Nat.card_antidiagonal _
  have hmass : ∑ e ∈ G, P.mass e ≤ (X^2)⁻¹ := by
    calc _ ≤ ∑ _e ∈ G, θl*θr := by
           apply sum_le_sum
           intro e he
           obtain ⟨z,hz,rfl⟩ := mem_image.mp he
           change (∏ v ∈ {C.key i z.1, C.key j z.2}, p v) ≤ _
           rw [Finset.prod_pair (hnn _ _)]
           exact mul_le_mul (pl z hz) (pr z hz) (hp _).1 hθl
         _ = (G.card:ℝ) * (θl*θr) := by simp
         _ ≤ (S.card:ℝ) * (θl*θr) := by gcongr
         _ ≤ _ := by simpa [S,mul_assoc] using hc
  let org := incident G id
  have hold (v) (hv : v.stage = i) : (org v).card ≤ (S.filter fun z => C.key i z.1 = v).card := by
    have he : org v = (S.filter (fun z => C.key i z.1 = v)).image (C.support i j) := by
      unfold org incident G Configuration.supports
      rw [Finset.filter_image]
      apply congrArg (Finset.image _)
      ext z
      have hnr : v ≠ C.key j z.2 := fun h => hne (hv.symm.trans (congrArg Key.stage h))
      simp [S, support,eq_comm,hnr]
    rw [he]; exact Finset.card_image_le
  have hnew (v) (hv : v.stage ≠ i) : (org v).card ≤ (S.filter fun z => C.key j z.2 = v).card := by
    have he : org v = (S.filter (fun z => C.key j z.2 = v)).image (C.support i j) := by
      unfold org incident G Configuration.supports
      rw [Finset.filter_image]
      apply congrArg (Finset.image _)
      ext z
      have hnl : v ≠ C.key i z.1 := fun h => hv (congrArg Key.stage h)
      simp [S,support,eq_comm,hnl]
    rw [he]; exact Finset.card_image_le
  let θ (v : Key) := if v.stage = i then θr else θl
  have hbud : P.DegreeBound G id ((X^3)⁻¹) := by
    apply P.degreeBound_of_card_mul G id θ _
    · intro v e he
      obtain ⟨heg,hve⟩ := mem_filter.mp he
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (show e ∈ G from heg)
      change v ∈ {C.key i z.1,C.key j z.2} at hve
      rcases mem_insert.mp hve with h | h
      · subst v
        have hd : C.support i j z \ {C.key i z.1} = {C.key j z.2} := by
          ext v; simp [support]; grind
        change P.mass (C.support i j z \ _) ≤ _
        rw [hd]
        simpa [θ,P,SelLaw.mass,selLaw,key] using pr z hz
      · have hh := mem_singleton.mp h
        subst v
        have hd : C.support i j z \ {C.key j z.2} = {C.key i z.1} := by
          ext v; simp [support]; grind
        change P.mass (C.support i j z \ _) ≤ _
        rw [hd]
        simpa [θ,P,SelLaw.mass,selLaw,key,hne.symm] using pl z hz
    · intro v
      by_cases hv : v.stage = i
      · obtain hh | hh := hl v
        · exact Or.inl ((hold v hv).trans hh)
        · right; simp only [θ,hv,if_true]; exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hold v hv)) hθr).trans hh
      · obtain hh | hh := hr v
        · exact Or.inl ((hnew v hv).trans hh)
        · right; simp only [θ,hv,if_false]; exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnew v hv)) hθl).trans hh
  let roots := G.biUnion id
  have hrsize : (roots.card : ℝ) ≤ X^q := by
    have h : roots.card ≤ 2*(n+1) := calc
      _ ≤ ∑ e ∈ G, e.card := card_biUnion_le
      _ ≤ ∑ _e ∈ G, 2 := sum_le_sum har
      _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 (hGsize.trans hSsize)
    exact (by exact_mod_cast h : (roots.card:ℝ) ≤ 2*((n:ℝ)+1)).trans hsize
  have hmean : (∑ e ∈ G, P.mass (id e)) * 2 ≤ X := calc
    _ ≤ ((X^2)⁻¹)*2 := mul_le_mul_of_nonneg_right hmass (by norm_num)
    _ ≤ 1*2 := by gcongr; apply inv_le_one_of_one_le₀; nlinarith
    _ ≤ X := by simpa using hX
  apply le_trans (P.mono ?_) (P.far_small G id roots 2 q (by linarith : 1 ≤ X) hq
    (fun e he => subset_biUnion_of_mem _ he) har (linear_of_card_two G har) hbud hrsize (by exact_mod_cast hmean) hmass)
  intro ω hh
  have hraw := C.selectedRow_card_le hne n W ω hmult
  change 2*2*q*q+q ≤ (((C.supports i j n).filter fun e => e ⊆ ω).card) 
  change (4*q*q+q)*W < _ at hh
  norm_num1 at *
  by_contra! hlt
  exact (not_lt_of_ge (hraw.trans (Nat.mul_le_mul_right W (by omega)))) hh

/-- Sum on a finite image under a non-injective map is no larger than the sum
on its domain for nonnegative weights. -/
private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (w : β → ℝ) (hw : ∀ x, 0 ≤ w x) : ∑ b ∈ S.image f, w b ≤ ∑ a ∈ S, w (f a) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert,Finset.sum_insert ha]
    by_cases hf : f a ∈ s.image f
    · rw [insert_eq_of_mem hf]; linarith [hw (f a)]
    · rw [sum_insert hf]; gcongr

/-- Union-of-rows conditional cost. No multiplicity factors appear here:
each candidate edge contributes to the cost only if incident to the specified
key, and exact duplicate supports are counted just once on the left. -/
theorem near_neighbor_le (rows : Finset (ℕ × ℕ)) (E : Finset (Finset Key)) (n : ℕ)
    (hE : E ⊆ rows.biUnion (fun ij => C.supports ij.1 ij.2 n)) (he2 : ∀ e ∈ E, e.card = 2)
    (U : Finset Key) (p : Key → ℝ) (hp : Legal p) (θ : ℕ → ℝ)
    (hθ : ∀ i, 0 ≤ θ i)
    (hpl : ∀ ij ∈ rows, ∀ z ∈ C.rawPairs ij.1 ij.2 n, p (C.key ij.1 z.1) ≤ θ ij.1)
    (hpr : ∀ ij ∈ rows, ∀ z ∈ C.rawPairs ij.1 ij.2 n, p (C.key ij.2 z.2) ≤ θ ij.2)
    (v : Key) :
    (selLaw U p hp).neighbor E id v ≤ ∑ ij ∈ rows,
      (((C.rawPairs ij.1 ij.2 n).filter (fun z => C.key ij.1 z.1 = v)).card * θ ij.2 +
      ((C.rawPairs ij.1 ij.2 n).filter (fun z => C.key ij.2 z.2 = v)).card * θ ij.1) := by
  classical
  let P := selLaw U p hp
  let w (e : Finset Key) := if v ∈ e ∧ e.card = 2 then P.mass (e \ {v}) else 0
  have hw e : 0 ≤ w e := by dsimp [w]; split_ifs <;> first| exact P.mass_nonneg _| positivity
  let cand := rows.sigma fun ij => C.rawPairs ij.1 ij.2 n
  let code (z : (ij : ℕ × ℕ) × (ℕ × ℕ)) := C.support z.1.1 z.1.2 z.2
  have hin : E ⊆ cand.image code := by
    intro e he
    obtain ⟨ij,hr,hij⟩ := mem_biUnion.mp (hE he)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hij
    exact mem_image.mpr ⟨⟨ij,z⟩, mem_sigma.mpr ⟨hr,hz⟩,rfl⟩
  have hwc (ij : ℕ × ℕ) (hr : ij ∈ rows) (z : ℕ × ℕ) (hz : z ∈ C.rawPairs ij.1 ij.2 n) :
      w (C.support ij.1 ij.2 z) ≤ (if C.key ij.1 z.1 = v then θ ij.2 else 0) +
        if C.key ij.2 z.2 = v then θ ij.1 else 0 := by
    by_cases h2 : (C.support ij.1 ij.2 z).card = 2
    · have hne : C.key ij.1 z.1 ≠ C.key ij.2 z.2 := by
        intro h
        simp [support,h] at h2
      unfold w
      simp only [h2,and_true]
      by_cases hv : v ∈ C.support ij.1 ij.2 z
      · rw [if_pos hv]
        rcases mem_insert.mp hv with h | h
        · subst v
          have hf : C.support ij.1 ij.2 z \ {C.key ij.1 z.1} = {C.key ij.2 z.2} := by
            ext x; simp [support]; grind
          rw [hf]
          simpa [P,mass,selLaw,hne.symm] using hpr ij hr z hz
        · have h' := mem_singleton.mp h
          subst v
          have hf : C.support ij.1 ij.2 z \ {C.key ij.2 z.2} = {C.key ij.1 z.1} := by
            ext x; simp [support]; grind
          rw [hf]
          simpa [P,mass,selLaw,hne] using hpl ij hr z hz
      · rw [if_neg hv]; split_ifs <;> linarith [hθ ij.1,hθ ij.2]
    · simp only [w, h2, and_false, if_false]; split_ifs <;> linarith [hθ ij.1,hθ ij.2]
  calc
    _ = ∑ e ∈ E, w e := by
      unfold neighbor incident
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun e he => by simp [w,he2 e he,P])
    _ ≤ ∑ e ∈ cand.image code, w e := sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => hw _)
    _ ≤ ∑ z ∈ cand, w (code z) := sum_image_le_of_nonneg _ _ _ hw
    _ = ∑ ij ∈ rows, ∑ z ∈ C.rawPairs ij.1 ij.2 n, w (C.support ij.1 ij.2 z) := Finset.sum_sigma _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro ij hr
      calc
        _ ≤ ∑ z ∈ C.rawPairs ij.1 ij.2 n,
          ((if C.key ij.1 z.1 = v then θ ij.2 else 0) + if C.key ij.2 z.2 = v then θ ij.1 else 0) :=
          Finset.sum_le_sum (hwc ij hr)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]; simp

end Configuration
end Erdos66.Stream
