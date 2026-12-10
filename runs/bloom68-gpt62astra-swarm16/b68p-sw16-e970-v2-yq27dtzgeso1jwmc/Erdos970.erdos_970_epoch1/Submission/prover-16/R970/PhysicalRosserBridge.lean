import Submission.R970.PhysicalRosserActual
import Submission.R970.RosserFinite2

/-! # List-multiplicity bridge to the existing finite Rosser sieve
For `wantStop=false`, `trace` gives the selected tuples of `Rosser.moduli`.
For `wantStop=true` it records a rejected even take immediately, with no
arbitrary choices among the later, smaller primes. -/
namespace PhysicalRosser
open Finset Real Erdos970.Rosser
noncomputable section

def physicalCut (D : ℝ) : Cutoff := fun d p => decide ((d:ℝ)*(p:ℝ)^3 ≤ D)

def trace (T : Cutoff) (wantStop : Bool) : List ℕ → ℕ → Bool → List (List ℕ)
  | [],_,_ => if wantStop then [] else [[]]
  | p::ps,d,check => trace T wantStop ps d check ++
      (if check && !(T d p) then (if wantStop then [[p]] else [])
       else (trace T wantStop ps (d*p) (!check)).map (p::·))

theorem moduli_trace (T : Cutoff) (ps : List ℕ) (d : ℕ) (check : Bool) :
    moduli T ps d check = (trace T false ps d check).map (fun v => d*v.prod) := by
  induction ps generalizing d check with
  | nil => simp [trace,moduli]
  | cons p ps ih => cases check <;> cases h : T d p <;> simp [trace,moduli,h,ih,Function.comp_def,mul_assoc]

lemma trace_sublist (T : Cutoff) (r : Bool) {ps v : List ℕ} {d : ℕ} {f : Bool} (h : v∈trace T r ps d f) : v.Sublist ps := by
  induction ps generalizing v d f with
  | nil => cases r <;> simp_all [trace]
  | cons p ps ih =>
    rw [trace,List.mem_append] at h
    rcases h with h|h
    · exact (ih h).cons _
    · split at h
      · cases r <;> simp_all
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h; exact (ih hw).cons_cons _

lemma trace_nodup (T : Cutoff) (r : Bool) {ps : List ℕ} (hps : ps.Nodup) (d : ℕ) (f : Bool) :
    (trace T r ps d f).Nodup := by
  induction ps generalizing d f with
  | nil => cases r <;> simp [trace]
  | cons p ps ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hps
    rw [trace,List.nodup_append']; refine ⟨ih ht _ _,?_,?_⟩
    · split
      · cases r <;> simp
      · exact (ih ht _ _).map List.cons_injective
    · intro v hv hw; apply hn ((trace_sublist T r hv).subset ?_)
      split at hw
      · cases r <;> simp_all
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw; exact .head _

lemma Legal.snoc {D v} (h : Legal D v) (p : ℕ) (hp : Even (v.length+1) → (v.prod:ℝ)*(p:ℝ)^3 ≤ D) :
    Legal D (v++[p]) := by
  intro a q t he ho
  rcases eq_or_ne t [] with rfl|ht
  · obtain ⟨rfl,rfl⟩ := (show v=a ∧ p=q by simpa using he); exact hp ho
  · rw [← List.dropLast_concat_getLast ht,← List.cons_append,← List.append_assoc] at he
    exact h _ _ _ (by simpa only [List.dropLast_concat] using congrArg List.dropLast he) ho

private lemma odd_step (v : List ℕ) (p : ℕ) : decide (Odd (v++[p]).length) = !decide (Odd v.length) := by
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,← decide_not]
  congr 1; apply propext; rw [Nat.odd_iff,Nat.odd_iff]; omega

/-- Exact physical prefix invariant on arbitrary source lists; descending order
is needed only later to identify the products uniquely, not for this lemma. -/
lemma trace_sound (D : ℝ) (r : Bool) (ps v : List ℕ) (hv : Legal D v) (u : List ℕ)
    (hu : u ∈ trace (physicalCut D) r ps v.prod (decide (Odd v.length))) :
    if r then FirstStop D (v++u) else Legal D (v++u) := by
  induction ps generalizing v u with
  | nil => cases r <;> simp_all [trace]
  | cons p ps ih =>
    rw [trace,List.mem_append] at hu
    rcases hu with h|h
    · exact ih v hv u h
    · split at h
      · rename_i fail
        have hh : Odd v.length ∧ D < (v.prod:ℝ)*(p:ℝ)^3 := by simpa [physicalCut] using fail
        cases r <;> simp_all only [Bool.false_eq_true,↓reduceIte,List.not_mem_nil,List.mem_singleton]
        subst u; exact ⟨v,p,rfl,hv,by rw [Nat.even_iff]; rw [Nat.odd_iff] at hh; omega,hh.2⟩
      · rename_i pass
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
        have hp : Even (v.length+1) → (v.prod:ℝ)*(p:ℝ)^3 ≤ D := by
          intro he; by_contra! hbad; apply pass
          have ho : Odd v.length := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
          have hno : physicalCut D v.prod p = false := decide_eq_false hbad.not_ge
          simp [ho,hno]
        have h := ih (v++[p]) (hv.snoc p hp) w (by simpa only [odd_step,List.prod_append,List.prod_cons,List.prod_nil,mul_one] using hw)
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

private lemma trace_mem (D : ℝ) (r : Bool) {ps v : List ℕ} (h : v∈trace (physicalCut D) r ps 1 false) :
    if r then FirstStop D v else Legal D v := by
  have hok : Legal D [] := by intro a p t h; simp at h
  simpa using trace_sound D r ps [] hok v (by simpa using h)

lemma trace_product_nodup (D : ℝ) (r : Bool) {ps : List ℕ} (hs : ps.Pairwise (· > ·)) (hp : ∀ p∈ps, p.Prime) :
    ((trace (physicalCut D) r ps 1 false).map List.prod).Nodup := by
  apply List.Nodup.map_on _ (trace_nodup _ _ hs.nodup _ _)
  intro v hv u hu h
  have hv' := trace_sublist _ r hv; have hu' := trace_sublist _ r hu
  exact word_prod_inj (hs.sublist hv') (hs.sublist hu') (fun _ h => hp _ (hv'.subset h)) (fun _ h => hp _ (hu'.subset h)) h

/-- A bridge for sums with multiplicities: the actual `Rosser.moduli` list,
and the number of immediate first-stop traces, not merely finset images. -/
theorem recursive_compact : ∃ M : ℝ, 0<M ∧ ∀ (D : ℝ), 1<D → ∀ ps : List ℕ,
    ps.Pairwise (· > ·) → (∀ p∈ps, p.Prime ∧ (p:ℝ)^2 ≤ D) →
    ((moduli (physicalCut D) ps 1 false).map (fun d : ℕ => √(D/(d:ℝ)))).sum +
        ((trace (physicalCut D) true ps 1 false).length:ℝ) ≤ M*D/(log D)^2 := by
  obtain ⟨M,hM,H⟩ := support_stops_compact
  refine ⟨M,hM,?_⟩; intro D hD ps hs hp
  let T := physicalCut D
  let prodList (r : Bool) := (trace T r ps 1 false).map List.prod
  have hsub (r : Bool) : (prodList r).toFinset ⊆ wordModuli (if r then FirstStop D else Legal D) ps.toFinset := by
    intro d hd; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hv' := trace_sublist T r hv; have h := trace_mem D r hv
    apply mem_wordModuli.mpr ⟨v,rfl,hs.sublist hv',fun p h => List.mem_toFinset.mpr (hv'.subset h),?_⟩
    cases r <;> simpa using h
  have hn (r) := trace_product_nodup D r hs (fun p h => (hp p h).1)
  have he : moduli T ps 1 false = prodList false := by simp [prodList,moduli_trace]
  have hl : (trace T true ps 1 false).length = (prodList true).toFinset.card := by
    rw [List.toFinset_card_of_nodup (hn true),List.length_map]
  have hbd := H D hD ps.toFinset (fun p hp' => hp p (List.mem_toFinset.mp hp'))
  change ((moduli T ps 1 false).map (fun d : ℕ => √(D/(d:ℝ)))).sum + ((trace T true ps 1 false).length:ℝ) ≤ _
  rw [he,← List.sum_toFinset _ (hn false),hl]
  apply (add_le_add ?_ ?_).trans hbd
  · exact sum_le_sum_of_subset_of_nonneg (hsub false) (fun d _ _ => sqrt_nonneg _)
  · exact_mod_cast card_le_card (hsub true)

end
end PhysicalRosser
