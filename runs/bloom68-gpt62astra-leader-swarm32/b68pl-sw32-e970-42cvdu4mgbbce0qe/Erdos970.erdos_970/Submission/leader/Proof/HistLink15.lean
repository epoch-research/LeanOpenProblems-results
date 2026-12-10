import Submission.Proof.SignedRow15
import Submission.Proof.Pattern16

/-! Exact identification of the signed-row observable with the cost-pattern catalog.
The cost key is the multiset of rounded costs, not a list of actual prime identities. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HistLink15
open Finset Filter Erdos970.Row15 Erdos970.CostPoly15 Erdos970.PrimeBank15 Erdos970.Mertens10 Erdos970.ShelfGrid15
open scoped Classical
noncomputable section
private theorem key_insert (c : ℕ→ℕ) {p:ℕ} {S:Finset ℕ} (hp:p∉S) (hc:∀i∈S, c i≤c p) : key c (insert p S)= c p :: key c S := by
  rw [key,insert_val_of_notMem hp,Multiset.map_cons,Multiset.sort_cons]
  · rfl
  intro x hx; obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx; exact hc _ hi

/-- A general test on the WHOLE price word sees exactly the same model on distinct
subsets as on subsequences of a nonincreasing-cost, nodup list. -/
private theorem fold (c : ℕ→ℕ) (z:ℕ→ℝ) (f:List ℕ→ℝ) (L : List ℕ)
    (hd:L.Nodup) (hc:L.Pairwise (fun p q ↦ c q≤c p)) :
    (∑S∈L.toFinset.powerset, f (key c S)*(∏ i∈S,z i)) =
    (L.sublists'.map (fun s ↦ f (s.map c)*(s.map z).prod)).sum := by
  induction L generalizing f with
  | nil => simp [key]
  | cons p L ih =>
    obtain ⟨hmem,hno⟩ := List.nodup_cons.mp hd
    obtain ⟨hhi,hord⟩ := List.pairwise_cons.mp hc
    have h : p∉L.toFinset := by simpa using hmem
    rw [List.toFinset_cons,sum_powerset_insert h,List.sublists'_cons,List.map_append,List.sum_append]
    congr 1
    · exact ih f hno hord
    · calc
        _ = ∑ S∈L.toFinset.powerset, (f (c p::key c S)*z p)*(∏i∈S,z i) := by
          apply sum_congr rfl; intro S hS
          have hsub := mem_powerset.mp hS; have hn : p∉S := fun hh ↦ h (hsub hh)
          have ch := key_insert c hn (fun _ hi ↦ hhi _ (List.mem_toFinset.mp (hsub hi)))
          rw [ch,prod_insert hn]; ring
        _ = _ := by
          rw [ih (fun s ↦ f (c p::s)*z p) hno hord,List.map_map]
          congr 1; apply List.map_congr_left; intro s hs; simp only [Function.comp_apply,List.map_cons,List.prod_cons]; ring

/-- The `.hist` actually consumed by e.g. f301/f248 can replace the finite-subset
histogram of f298/f380 with no combinatorial factor, even in repeated shelves. -/
theorem hist_eq (c : ℕ→ℕ) (z:ℕ→ℝ) (L : List ℕ) (r:List ℕ)
    (hd:L.Nodup) (hc:L.Pairwise (fun p q ↦ c q≤c p)) :
    hist c L.toFinset z r = Pattern16.hist c z L r := by
  have h := fold c z (fun a ↦ if a=r then 1 else 0) L hd hc
  simpa only [hist,sum_filter,Pattern16.hist,ite_mul,one_mul,zero_mul,eq_comm (a:=r)] using h

def PList (w:ℝ) := (medium w).sort (·≥·)

set_option maxRecDepth 6000 in
theorem cell_of_prime (w:ℝ) (hw : 1≤w) {p:ℕ} (hp:p∈medium w) : ∃ i<J, p∈shell w (i+1) := by
  rw [medium,←edge_last w,←shell_union w hw] at hp
  simpa only [mem_biUnion,mem_range] using hp

theorem cost_on (w:ℝ) (hw : 1≤w) : MonotoneOn (primeCost w) (medium w : Set ℕ) := by
  intro p hp q hq hpq
  obtain ⟨i,hi,hpi⟩ := cell_of_prime w hw hp
  obtain ⟨k,hk,hqk⟩ := cell_of_prime w hw hq
  rw [primeCost_eq w hw _ _ hpi,primeCost_eq w hw _ _ hqk]; apply Nat.add_le_add_right
  by_contra! hn
  have h1 := (mem_Ioc.mp (mem_filter.mp hpi).1).1
  have h2 := (mem_Ioc.mp (mem_filter.mp hqk).1).2
  simp only [Nat.add_sub_cancel] at h1
  have := Nat.floor_mono (edge_mono w hw (show k+1 ≤ i by omega)); omega

theorem actual_hist (w:ℝ) (hw : 1≤w) (z : ℕ→ℝ) (r : List ℕ) :
    hist (primeCost w) (medium w) z r = Pattern16.hist (primeCost w) z (PList w) r := by
  have hn : (PList w).Nodup := sort_nodup _ _
  have hp := pairwise_sort (medium w) (·≥·)
  have h : (PList w).Pairwise (fun p q ↦ primeCost w q≤primeCost w p) := by
    apply List.Pairwise.imp_of_mem _ hp
    intro p q hp hq hpq; exact cost_on _ hw ((Finset.mem_sort (r := (·≥·))).mp hq) ((Finset.mem_sort (r := (·≥·))).mp hp) hpq
  simpa [PList] using hist_eq _ z (PList w) r hn h

/-- Histogram outside the support of admissible patterns is zero even for signed
weights. Thus nonzero empirical defect directly provides a catalog-legal profile. -/
theorem pattern_zero {c:ℕ→ℕ} {L r:List ℕ} {b:ℕ} (hr:r.sum≤b) (h:r∉Pattern16.pats c L b) (z:ℕ→ℝ) :
    Pattern16.hist c z L r=0 := by
  unfold Pattern16.hist
  apply List.sum_eq_zero; intro x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
  have he : r≠s.map c := by
    rintro rfl; exact h (mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩),hr⟩)
  simp [he]

/-- Deviation on the observed tiny-prime survivors, in the catalog's literal
subsequence-histogram form. The prime model is compared at the observed mass. -/
def catalogDefect (H : ℕ→ℕ→Prop) (w:ℝ) (n:ℕ) (l:List ℕ) :=
  let I := avoid H (small w) n
  (∑ j∈I, Pattern16.hist (primeCost w) (hits H j) (PList w) l)
    - I.card*Pattern16.hist (primeCost w) (fun p ↦ (p:ℝ)⁻¹) (PList w) l

theorem defect_eq (H : ℕ→ℕ→Prop) (w:ℝ) (hw : 1≤w) (n:ℕ) (l:List ℕ) :
    defect H w n l = catalogDefect H w n l := by
  simp only [defect,catalogDefect,total,one_mul,actual_hist w hw]

/-- Complete signed diagnostic with exactly the catalog semantics: the nontrivial
price profile is in both the true dictionary AND a universally fixed finite bank. -/
theorem catalog_diagnostic (K : ℕ) (δ c₀:ℝ) (hd:0<δ) (hc0:0<c₀) :
    ∃ ε>0, ∀ᶠ w:ℝ in atTop, ∀ (a:ℤ) (Y q t:ℕ), 0<q → t≤K → w^c₀ ≤ size a Y q →
      (∀ p∈small (w^2), ¬p∣q) →
      |disc (Z a Y (small (w^2))) ((Y:ℝ)*V (small (w^2))) q| ≤ (Y:ℝ)*V (small w)*(clip w t+δ)/q ∨
      ε*(size a Y q)*V (small w) < |((avoid (slotHit a q) (small w) (size a Y q)).card:ℝ) - (size a Y q)*V (small w)| ∨
      ∃ l∈words K K, l≠[] ∧ l∈Pattern16.pats (primeCost w) (PList w) t ∧
        l.sum≤t ∧ ε*(size a Y q)*V (small w) < |catalogDefect (slotHit a q) w (size a Y q) l| := by
  obtain ⟨ε,he,h⟩ := signed_diagnostic K δ c₀ hd hc0
  refine ⟨ε,he,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with w h hw a Y q t hq ht hs hf
  rcases h a Y q t hq ht hs hf with good|core|⟨l,hl,hne,hsum,bad⟩
  · exact Or.inl good
  · exact Or.inr (Or.inl core)
  rw [defect_eq _ _ hw] at bad
  refine Or.inr (Or.inr ⟨l,hl,hne,?_,hsum,bad⟩)
  by_contra hb
  have h0 : catalogDefect (slotHit a q) w (size a Y q) l=0 := by
    simp [catalogDefect,pattern_zero hsum hb]
  have hv : 0≤V (small w) := by
    apply prod_nonneg; intro p hp; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (mem_filter.mp hp).2.one_le))
  rw [h0,abs_zero] at bad; exact (not_lt_of_ge (mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg _)) hv)) bad

#print axioms actual_hist
#print axioms catalog_diagnostic
#print axioms pattern_zero
end
end Erdos970.HistLink15
