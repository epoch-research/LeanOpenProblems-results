import Submission.EG.LocalPackets
import Submission.EG.LocalTurns

/-! # Rounding the real connectors of a partial routing

Complete the partial permutation with empty-charge dummy connectors. The
two ends of a real connector receive its full weight; its two terms are
estimated by summing over the turns at the corresponding pivots. -/
namespace EG184.Local
open Finset SimpleGraph
universe u

open Classical in
theorem select_partial {E U V : Type u} [Fintype E] [Fintype U] [Fintype V]
    (p : ℕ) (hp : 0 < p) (pre post : E → U) (hpre : Function.Injective pre) (hpost : Function.Injective post)
    (len : E → ℕ) (hl : ∀ e, 0 < len e) (base : U → ℕ)
    (he : ∀ e, base (pre e) + len e ≡ base (post e) [MOD p])
    (hit : E → Finset V) (hd : ∀ e, (hit e).card ≤ 2)
    (rnd : ∀ (I A : Type u) [Fintype I] [Fintype A], RoundProp I A V) :
    ∃ (σ : Equiv.Perm U) (M : Finset E) (r : U → ℕ), (∀ e, σ (pre e) = post e) ∧
      (∀ b, r b < 2*p) ∧ (∀ e ∉ M, r (pre e) + len e ≤ r (post e)) ∧
      ∀ v, ((M.filter fun e => v ∈ hit e).card : ℝ) ≤
        (∑ e : E, if v ∈ hit e then (len e:ℝ)/(p:ℝ) else 0) + 5 := by
  classical
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair pre post hpre hpost
  let dummy (b : U) := gap p (base b%p) (base (σ b)%p) + p
  let n (b : U) := if h : b ∈ Set.range pre then len h.choose else dummy b
  let H (b : U) := if h : b ∈ Set.range pre then hit h.choose else ∅
  have hn (e : E) : n (pre e) = len e := by
    have h : pre e ∈ Set.range pre := ⟨e,rfl⟩
    simp only [n,dif_pos h,hpre h.choose_spec]
  have hH (e : E) : H (pre e) = hit e := by
    have h : pre e ∈ Set.range pre := ⟨e,rfl⟩
    simp only [H,dif_pos h,hpre h.choose_spec]
  have hn' (b : U) : 0 < n b := by
    by_cases h : b ∈ Set.range pre
    · obtain ⟨e,rfl⟩ := h; simpa [hn] using hl e
    · simp only [n,dif_neg h,dummy]; omega
  have phase (b : U) : base b + n b ≡ base (σ b) [MOD p] := by
    by_cases h : b ∈ Set.range pre
    · obtain ⟨e,rfl⟩ := h; simpa only [hn,hσ] using he e
    · have hh := gap_congr (Nat.mod_lt (base b) hp) (Nat.mod_lt (base (σ b)) hp)
      simpa only [Nat.ModEq,n,dif_neg h,dummy,← Nat.add_assoc,Nat.add_mod_right,
        Nat.mod_add_mod,Nat.mod_mod] using! hh
  have hcard (b : U) : (H b).card ≤ 2 := by unfold H; split <;> first | exact hd _ | simp
  obtain ⟨M,r,hr,hinc,hload⟩ := round_links p hp σ n base hn' phase H hcard rnd
  let S := univ.filter fun e => pre e ∈ M
  refine ⟨σ,S,r,hσ,hr,?_,?_⟩
  · intro e he
    simpa only [hn,hσ] using hinc (pre e) (show pre e ∉ M by simpa [S] using he)
  · intro v
    let pay (b : U) := if v ∈ H b then (n b:ℝ)/(p:ℝ) else 0
    have hs : (∑ b, pay b) = ∑ e : E, if v ∈ hit e then (len e:ℝ)/(p:ℝ) else 0 := by
      rw [← sum_subset (s₁ := univ.image pre) (s₂ := univ) (subset_univ _) (f := pay) (by
        intro b _ hb
        have h : b ∉ Set.range pre := fun ⟨e,he⟩ => hb (he ▸ mem_image_of_mem pre (mem_univ e))
        simp only [pay,H,dif_neg h,notMem_empty,if_false]),sum_image hpre.injOn]
      simp only [pay,hH,hn]
    have h := hload v
    change _ ≤ (∑ b, pay b) + 5 at h
    rw [hs] at h
    apply le_trans _ h; apply Nat.cast_le.mpr
    apply card_le_card_of_injOn pre _ hpre.injOn
    intro e hm
    obtain ⟨hm,hv⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).2,(hH e).symm ▸ hv⟩

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V → ℕ} {l : ℕ}
  {skip : V → Option V} {d : V → V → Bool}

open Classical in
/-- Charge a turn to its pivot and one endpoint. Even summing over *all* turns,
the normalized load is at most two plus the spacing bill. -/
theorem turn_load (W : ∀ u, Turns G x l u skip d) (N : ∀ u, Fin (W u).n → V)
    (hn : ∀ u, Function.Injective (N u)) (hm : ∀ u i, N u i ∈ group G x l u)
    (hb : ∀ u i, circ x l ((W u).inc i) ((W u).out i) ≤ rad G x l u (N u i)) (v : V) :
    (∑ q : Σ u, Fin (W u).n, if v ∈ ({q.1, N q.1 q.2} : Finset V) then
      (circ x l ((W q.1).inc q.2) ((W q.1).out q.2) : ℝ)/(2:ℝ)^l else 0) ≤ 2 + bill G x l v := by
  classical
  let cost (u : V) (i : Fin (W u).n) := (circ x l ((W u).inc i) ((W u).out i) : ℝ)/(2:ℝ)^l
  have nn (u i) : 0 ≤ cost u i := by dsimp [cost]; positivity
  have own (u : V) : ∑ i, cost u i ≤ 2 := by
    dsimp [cost]; rw [← sum_div, ← Nat.cast_sum, div_le_iff₀ (by positivity)]
    exact_mod_cast (W u).total
  have opp (u : V) : (∑ i, if v = N u i then cost u i else 0) ≤
      if G.Adj u v ∧ Across x l u v then (rad G x l u v : ℝ)/(2:ℝ)^l else 0 := by
    by_cases h : ∃ i, v = N u i
    · obtain ⟨i,rfl⟩ := h
      have hh := (mem_group ..).mp (hm u i)
      simp only [(hn u).eq_iff, sum_ite_eq,mem_univ,if_true,if_pos hh]
      apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast hb u i
    · simp only [not_exists] at h
      simp only [if_neg (h _),sum_const_zero]
      split <;> positivity
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ u : V, ∑ i : Fin (W u).n, ((if v = u then cost u i else 0) + (if v = N u i then cost u i else 0)) := by
      apply sum_le_sum; intro u _; apply sum_le_sum; intro i _
      change (if v ∈ ({u,N u i} : Finset V) then cost u i else 0) ≤ _
      simp only [mem_insert,mem_singleton]
      split_ifs <;> have := nn u i <;> first | linarith | tauto
    _ = (∑ i, cost v i) + ∑ u, ∑ i, if v = N u i then cost u i else 0 := by
      simp only [sum_add_distrib,sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,if_true]
    _ ≤ _ := add_le_add (own v) (sum_le_sum fun u _ => opp u)
    _ = _ := by simp [bill,rad]

end

theorem sum_inject_le {A B : Type*} [Fintype A] [Fintype B] (f : A → B) (hf : Function.Injective f)
    (g : B → ℝ) (hg : ∀ b, 0 ≤ g b) : (∑ a, g (f a)) ≤ ∑ b, g b := by
  classical
  rw [← sum_image hf.injOn]; exact sum_le_univ_sum_of_nonneg hg

end EG184.Local
