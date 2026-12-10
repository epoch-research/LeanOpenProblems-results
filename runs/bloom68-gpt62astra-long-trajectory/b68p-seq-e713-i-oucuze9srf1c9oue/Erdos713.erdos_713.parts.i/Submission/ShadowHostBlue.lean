import Submission.ShadowHostThin
import Submission.ShadowHostFlag

/-! Array estimates for the blue-count field. These are unrestricted ordered
samples (not samples inside a chosen block). The large closing triples are
charged to their actual block labels. -/
namespace Shadow713.Host
open Finset Function SimpleGraph LinearRemoval
noncomputable section
private theorem outside_pair : ∀ i j : Fin 7, i ≠ j → (univ \ {i,j}).card = 5 := by decide
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {P B : Type*} [Fintype P] [Fintype B]

private def inad (T : Trace P B) := univ.filter fun x : Fin 7 → P ↦ Injective x ∧ ¬T.admissible x

private theorem inad_bound (T : Trace P B) : (inad T).card ≤ 49*(T.badPairs.card*(Fintype.card P)^5) := by
  let E (ij : Fin 7 × Fin 7) := univ.filter fun x : Fin 7 → P ↦ ij.1 ≠ ij.2 ∧ (x ij.1,x ij.2) ∈ T.badPairs
  refine (Marked.by_cover (inad T) univ E (T.badPairs.card*(Fintype.card P)^5) ?_ ?_).trans_eq (by simp)
  · intro x hx; obtain ⟨hj,hn⟩ := (mem_filter.mp hx).2
    have bad : ¬∀ i j, i ≠ j → ¬T.bad (x i) (x j) := fun ha ↦ hn ⟨hj,ha⟩
    push_neg at bad; obtain ⟨i,j,d,h⟩ := bad
    exact ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,d,mem_filter.mpr ⟨mem_univ _,hj.ne d,h⟩⟩⟩
  · rintro ⟨i,j⟩ _; by_cases d : i = j; · simp [E,d]
    apply Marked.by_fibres _ _ (fun x : Fin 7 → P ↦ (x i,x j)) _ (fun _ h ↦ (mem_filter.mp h).2.2)
    intro q _; let S := (univ \ {i,j} : Finset (Fin 7))
    refine (card_le_card_of_injOn (t := (univ : Finset (S → P))) (fun (x : Fin 7 → P) (a : S) ↦ x a.val) (fun _ _ ↦ mem_univ _) ?_).trans_eq (by simp only [card_univ,Fintype.card_fun,Fintype.card_coe,S,outside_pair i j d])
    intro x hx y hy he; simp only [mem_coe,mem_filter] at hx hy
    have hxy := hx.2.trans hy.2.symm; funext a
    rcases eq_or_ne a i with rfl|h₁; · exact congrArg Prod.fst hxy
    rcases eq_or_ne a j with rfl|h₂; · exact congrArg Prod.snd hxy
    exact congrFun he ⟨a,by simp [S,h₁,h₂]⟩

private def heavy (T : Trace P B) (k : ℝ) := univ.filter fun x : Fin 7 → P ↦ k/2 ≤ (T.mult {x 4,x 5,x 6} : ℝ)

private def code (x : Fin 7 → P) : (Fin 3 → P) × (Fin 4 → P) := (![x 4,x 5,x 6],![x 0,x 1,x 2,x 3])
private theorem code_inj : Injective (code (P := P)) := by
  intro x y h; have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
  funext i; fin_cases i
  exacts [congrFun h₂ 0,congrFun h₂ 1,congrFun h₂ 2,congrFun h₂ 3,congrFun h₁ 0,congrFun h₁ 1,congrFun h₁ 2]

private theorem closing_sum (T : Trace P B) {d : ℕ} (hd : ∀ b, (T.block b).card ≤ d) :
    ∑ x : Fin 7 → P, T.mult {x 4,x 5,x 6} ≤ Fintype.card B*(d^3*(Fintype.card P)^4) := by
  change (∑ x : Fin 7 → P, (T.pool {x 4,x 5,x 6}).card) ≤ _
  rw [sum_fibres]; refine (sum_le_sum ?_).trans_eq (by simp : (∑ _ : B, d^3*(Fintype.card P)^4) = _)
  intro b _; refine (card_le_card_of_injOn (t := (Fintype.piFinset fun _ : Fin 3 ↦ T.block b) ×ˢ (univ : Finset (Fin 4 → P))) code ?_ code_inj.injOn).trans ?_
  · intro x hx; simp only [mem_coe,mem_filter,mem_univ,true_and,Trace.pool,insert_subset_iff,singleton_subset_iff] at hx
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_univ _⟩; intro j; fin_cases j; exacts [hx.1,hx.2.1,hx.2.2]
  · simp only [card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fun,Fintype.card_fin]; gcongr; exact hd b

private theorem heavy_bound (T : Trace P B) {d : ℕ} (hd : ∀ b, (T.block b).card ≤ d) (k : ℝ) :
    ((heavy T k).card : ℝ)*(k/2) ≤ Fintype.card B*((d:ℝ)^3*(Fintype.card P : ℝ)^4) := by
  calc _ = ∑ _x ∈ heavy T k, k/2 := by simp
       _ ≤ ∑ x ∈ heavy T k, (T.mult {x 4,x 5,x 6} : ℝ) := sum_le_sum (fun _ h ↦ (mem_filter.mp h).2)
       _ ≤ ∑ x : Fin 7 → P, (T.mult {x 4,x 5,x 6} : ℝ) := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.cast_nonneg _)
       _ ≤ _ := by exact_mod_cast closing_sum T hd

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V} {k e t : ℝ} {d : ℕ}

/-- In actual scale units, the only leading error is the exceptional ordered
pair count. Both packet collisions and heavy closings cost one power of `k`. -/
theorem blue_bound (sqf : SquareFree G) (free : J.Free G) (env : Budget G k e d) (ht : k/2 ≤ (1-2*t)*k-197) :
    let T := selected G p k t
    ((blueCopies sideRows T.blue).card : ℝ) ≤ 50176*T.badPairs.card*k^10 + 1800000*k^13 := by
  let T := selected G p k t; let N : ℝ := Fintype.card (Point G p)
  have kp : 0 < k := by linarith only [env.one]
  have hn : N ≤ 4*k^2 := (env.size p).trans (mul_le_mul_of_nonneg_right (by linarith only [env.small_le]) (sq_nonneg _))
  have H (b) : (T.block b).card ≤ d := (block_cap sqf b).trans (env.cap p)
  have hc : ((heavy T k).card : ℝ) ≤ 4096*k^13 := by
    apply le_of_mul_le_mul_right (a := k/2) _ (by positivity)
    have hh := heavy_bound T H k; rw [env.order] at hh
    calc _ ≤ _ := hh
         _ ≤ k^3*((2*k)^3*(4*k^2)^4) := by gcongr; exact env.two
         _ = _ := by ring
  have hb : ((inad T).card : ℝ) ≤ 50176*T.badPairs.card*k^10 := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (inad_bound T); push_cast at hh
    calc _ ≤ _ := hh
         _ ≤ 49*(T.badPairs.card*(4*k^2)^5) := by gcongr
         _ = _ := by ring
  have hco : ((conflicts G p).card:ℝ) ≤ 1769472*k^13 := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (conflicts_cost (p := p) sqf env.cap); push_cast at hh
    calc _ ≤ _ := hh
         _ ≤ 36*((4*k^2)^3 * (4*(3*k)*((2*k)^2*(4*k^2)^2))) := by
           gcongr <;> first | exact env.two | exact hn | linarith only [env.two,env.one]
         _ = _ := by ring
  have sub : blueCopies sideRows T.blue ⊆ inad T ∪ heavy T k ∪ conflicts G p := by
    intro x hx; by_cases ha : T.admissible x
    · by_cases hcl : x ∈ conflicts G p; · exact mem_union_right _ hcl
      have hx' : x ∈ blueCopies sideRows (raw G p).blue := hx
      obtain ⟨F⟩ := thin_place (p := p) (x := x) sqf hx' (good_rad (x := x) (k := k) (t := t) ha) (good_nonadj (x := x) (k := k) (t := t) ha) hcl
      have force := force_mult (x := x) (k := k) (t := t) sqf free ha F
      have hh : x ∈ heavy T k := by
        simp only [heavy,mem_filter,mem_univ,true_and]
        convert ht.trans force using 2 <;> congr!
      exact mem_union_left _ (mem_union_right _ hh)
    · have hh : x ∈ inad T := by simp only [inad,mem_filter,mem_univ,true_and]; exact ⟨(mem_blueCopies.mp hx).1,ha⟩
      exact mem_union_left _ (mem_union_left _ hh)
  have hh := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hh' := (Nat.cast_le (α := ℝ)).mpr hh; push_cast at hh'
  change ((blueCopies sideRows T.blue).card : ℝ) ≤ _; linarith only [hh',hb,hc,hco,pow_nonneg kp.le 13]

end
end Shadow713.Host
