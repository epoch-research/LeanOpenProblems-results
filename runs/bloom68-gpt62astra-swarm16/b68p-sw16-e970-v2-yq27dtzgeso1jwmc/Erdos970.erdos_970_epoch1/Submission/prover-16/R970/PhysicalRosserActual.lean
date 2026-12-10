import Submission.R970.PhysicalRosserCount

/-! # Actual support and first stops, both as moduli and as tuples -/
namespace PhysicalRosser
open Finset Real
noncomputable section

/-- Enumerate all distinct decreasing tuples from `P` and keep exactly those
satisfying `test`. In particular no length truncation or rough-prime cutoff is
part of the *physical* definition. -/
def wordModuli (test : List ℕ → Prop) (P : Finset ℕ) : Finset ℕ := by
  classical
  exact (P.powerset.filter fun T => test (T.sort (· ≥ ·))).image (fun T => (T.sort (· ≥ ·)).prod)
def support (D : ℝ) := wordModuli (Legal D)
def stops (D : ℝ) := wordModuli (FirstStop D)

lemma mem_wordModuli {test : List ℕ → Prop} {P : Finset ℕ} {d : ℕ} :
    d∈wordModuli test P ↔ ∃ v : List ℕ, v.prod=d ∧ v.Pairwise (· > ·) ∧ (∀ p∈v, p∈P) ∧ test v := by
  classical
  constructor
  · intro h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨hsub,ht⟩ := mem_filter.mp hT
    exact ⟨_,rfl,(sortedGT_sort T).pairwise,fun p hp => mem_powerset.mp hsub ((mem_sort _).mp hp),ht⟩
  · rintro ⟨v,rfl,hs,hP,ht⟩
    have he := (List.toFinset_sort (· ≥ ·) hs.nodup).mpr (hs.imp fun h => h.le)
    apply mem_image.mpr ⟨v.toFinset,mem_filter.mpr ⟨mem_powerset.mpr (fun p hp => hP p (List.mem_toFinset.mp hp)),?_⟩,?_⟩ <;> simpa only [he]

lemma word_prod_inj {u v : List ℕ} (hu : u.Pairwise (· > ·)) (hv : v.Pairwise (· > ·))
    (hpu : ∀ p∈u, p.Prime) (hpv : ∀ p∈v, p.Prime) (h : u.prod=v.prod) : u=v := by
  have perm := (Nat.primeFactorsList_unique h hpu).trans (Nat.primeFactorsList_unique rfl hpv).symm
  exact perm.eq_of_pairwise' (hu.imp (S:= (· ≥ ·)) fun h => h.le) (hv.imp fun h => h.le)

lemma witnesses_of_mem {D : ℝ} {P : Finset ℕ} {d : ℕ} (h : d∈support D P ∨ d∈stops D P) : Witness D P d := by
  rcases h with h|h
  · obtain ⟨v,e,hs,hp,h⟩ := mem_wordModuli.mp h; exact ⟨v,e,hs,hp,h.near⟩
  · obtain ⟨v,e,hs,hp,h⟩ := mem_wordModuli.mp h; exact ⟨v,e,hs,hp,h.near⟩
lemma witness_size {D : ℝ} {P : Finset ℕ} {d : ℕ} (hD : 1 ≤ D) (hP : ∀ p∈P, p.Prime ∧ (p:ℝ)^2 ≤ D)
    (h : Witness D P d) : 0<d ∧ (d:ℝ) ≤ D := by
  obtain ⟨v,rfl,hs,hp,h⟩ := h
  exact ⟨List.prod_pos (fun p hm => (hP p (hp p hm)).1.pos),h.level hD hs (fun p hm => hP p (hp p hm))⟩

/-- The requested physical estimate. The stopped set needs no filter `e≤D`:
that inequality follows from the preceding even constraint and the top cap. -/
theorem support_stops_compact : ∃ M : ℝ, 0<M ∧ ∀ (D : ℝ), 1<D → ∀ P : Finset ℕ,
    (∀ p∈P, p.Prime ∧ (p:ℝ)^2 ≤ D) →
    (∑ d∈support D P, √(D/d)) + ((stops D P).card:ℝ) ≤ M*D/(log D)^2 := by
  obtain ⟨M,hM,h⟩ := compact
  refine ⟨2*M,by positivity,?_⟩
  intro D hD P hP
  have hs := h D hD P hP (support D P) (fun _ hd => witnesses_of_mem (.inl hd))
  have ht := h D hD P hP (stops D P) (fun _ hd => witnesses_of_mem (.inr hd))
  have hcard : ((stops D P).card:ℝ) ≤ ∑ d∈stops D P, √(D/d) := by
    calc _ = ∑ _d∈stops D P, (1:ℝ) := by simp
         _ ≤ _ := sum_le_sum (fun d hd => by
           obtain ⟨h0,h⟩ := witness_size hD.le hP (witnesses_of_mem (.inr hd))
           exact one_le_sqrt.mpr ((one_le_div (Nat.cast_pos.mpr h0)).mpr h))
  simp only [div_eq_mul_inv] at hs ht hcard ⊢; linarith only [hs,ht,hcard]

/-- Direct tuple interface for an arbitrary descending physical prime list. -/
def words (test : List ℕ → Prop) (ps : List ℕ) : List (List ℕ) := by
  classical exact ps.sublists.filter (fun v => decide (test v))
lemma words_mem {test : List ℕ → Prop} {v ps : List ℕ} : v∈words test ps ↔ v.Sublist ps ∧ test v := by
  classical simp [words]
theorem words_image {test : List ℕ → Prop} {ps : List ℕ} (hs : ps.Pairwise (· > ·)) :
    ((words test ps).map List.prod).toFinset = wordModuli test ps.toFinset := by
  classical
  ext d; rw [mem_wordModuli,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨v,h,e⟩; obtain ⟨h,h'⟩ := words_mem.mp h
    exact ⟨v,e,hs.sublist h,fun _ hm => List.mem_toFinset.mpr (h.subset hm),h'⟩
  · rintro ⟨v,e,ho,hP,ht⟩
    have hsub : v.Sublist ps := List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset ho.nodup (fun _ hp => List.mem_toFinset.mp (hP _ hp))) ho hs
    exact ⟨v,words_mem.mpr ⟨hsub,ht⟩,e⟩
lemma wordProducts_nodup {test : List ℕ → Prop} {ps : List ℕ} (hs : ps.Pairwise (· > ·)) (hp : ∀ p∈ps, p.Prime) :
    ((words test ps).map List.prod).Nodup := by
  apply List.Nodup.map_on
  · intro u hu v hv h
    have u' := (words_mem.mp hu).1; have v' := (words_mem.mp hv).1
    exact word_prod_inj (hs.sublist u') (hs.sublist v') (fun _ h => hp _ (u'.subset h)) (fun _ h => hp _ (v'.subset h)) h
  · classical exact (List.nodup_sublists.mpr hs.nodup).filter _

end
end PhysicalRosser
