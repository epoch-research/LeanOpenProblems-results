import FormalConjecturesUtil

/-! Removing a small common exceptional vertex set to balance all intercluster edge sets. -/
namespace Erdos184.CFS

/-- Edges of an ordered-pair edge set surviving a vertex deletion. -/
def stripEdges {V : Type*} [DecidableEq V] (E : Finset (V × V)) (X : Finset V) : Finset (V × V) :=
  E.filter (fun e ↦ e.1 ∉ X ∧ e.2 ∉ X)

/-- Edges incident to a vertex (including the vertex at either end). -/
def incidentEdges {V : Type*} [DecidableEq V] (E : Finset (V × V)) (v : V) : Finset (V × V) :=
  E.filter (fun e ↦ e.1 = v ∨ e.2 = v)

private lemma harm_nonneg (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]; positivity

/-- Lower bound on the decrease of the harmonic potential when deleting several edges. -/
private lemma harm_step {m k : ℕ} (hk : k ≤ m) (hm : 0 < m) :
    (m-k : ℝ) / m ≤ harmonic m - (harmonic k : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | h
    · simp
    have hm' : k ≤ m := by omega
    by_cases h0 : m=0
    · subst m; obtain rfl : k=0 := by omega
      norm_num [harmonic_succ]
    have hmpos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hmc : (k:ℝ) ≤ m := by exact_mod_cast hm'
    have hpos : (0:ℝ) < m+1 := by positivity
    have hdiv : (m-k : ℝ)/(m+1) ≤ (m-k)/m := by gcongr; linarith
    have hplus := ih hm' (by omega)
    simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Rat.cast_one]
    calc
      (_ : ℝ) = (m-k)/(m+1)+((m:ℝ)+1)⁻¹ := by field_simp; ring
      _ ≤ _ := by linarith

private lemma harm_mono {k m : ℕ} (h : k ≤ m) : (harmonic k : ℝ) ≤ harmonic m := by
  rcases m with _|m
  · obtain rfl : k=0 := by omega
    rfl
  have := harm_step h (by omega)
  have : (0:ℝ) ≤ (m+1-k : ℝ)/(m+1) := by
    apply div_nonneg _ (by positivity); exact sub_nonneg.mpr (by exact_mod_cast h)
  push_cast at *; linarith

private lemma strip_insert_card {V : Type*} [DecidableEq V] (E : Finset (V × V)) (X : Finset V) (v : V) :
    (stripEdges E (insert v X)).card + (incidentEdges (stripEdges E X) v).card = (stripEdges E X).card := by
  have he : stripEdges E (insert v X) = (stripEdges E X).filter (fun e ↦ ¬ (e.1 = v ∨ e.2 = v)) := by
    ext e; simp [stripEdges]; tauto
  rw [he,incidentEdges,add_comm,Finset.card_filter_add_card_filter_not]

open scoped Classical in
/-- Common outlier-stripping lemma for a family of edge sets. Every remaining edge set
has maximum incident degree at most its cardinality divided by `D`. -/
theorem exists_strip_balanced {V I : Type*} [DecidableEq V] (s : Finset I)
    (E : I → Finset (V × V)) (S : Finset V) (hS : ∀ i∈s, ∀ e∈E i, e.1∈S ∧ e.2∈S)
    (D : ℕ) (M : ℕ) (hM : ∀ i∈s, (E i).card ≤ M) :
    ∃ X ⊆ S, (X.card : ℝ) ≤ D * s.card * (1+Real.log M) ∧
    ∀ i ∈ s, ∀ v, D * (incidentEdges (stripEdges (E i) X) v).card ≤ (stripEdges (E i) X).card := by
  classical
  let m := fun (X : Finset V) (i : I) ↦ (stripEdges (E i) X).card
  let f := fun X : Finset V ↦ (X.card : ℝ) + D * ∑ i∈s, (harmonic (m X i) : ℝ)
  have h0 : ∅ ∈ S.powerset := by simp
  obtain ⟨X,hX,hbest⟩ := S.powerset.exists_min_image f ⟨_,h0⟩
  refine ⟨X,Finset.mem_powerset.mp hX,?_,?_⟩
  · have hcheap := hbest ∅ h0
    have nn : 0 ≤ ∑ i∈s, (harmonic (m X i) : ℝ) := Finset.sum_nonneg (fun i _ ↦ harm_nonneg _)
    have hu : ∑ i∈s, (harmonic (m ∅ i) : ℝ) ≤ ∑ _i∈s, (1+Real.log M) := by
      gcongr with i hi; refine (harm_mono ?_).trans (harmonic_le_one_add_log _)
      simpa [m,stripEdges] using hM i hi
    have hprod := mul_le_mul_of_nonneg_left hu (show 0≤(D:ℝ) by positivity)
    have hpos := mul_nonneg (show 0≤(D:ℝ) by positivity) nn
    simp only [f,Finset.card_empty,Nat.cast_zero,zero_add] at hcheap
    simp only [Finset.sum_const,nsmul_eq_mul] at hprod
    linarith only [hprod,hpos,hcheap,mul_assoc (D:ℝ) (s.card:ℝ) (1+Real.log M)]
  · intro i hi v; by_contra! bad
    let d := (incidentEdges (stripEdges (E i) X) v).card
    have hd : 0<d := by change m X i < D*d at bad; by_contra! nh; simp [show d=0 by omega] at bad
    obtain ⟨e,hen⟩ := Finset.card_pos.mp hd
    obtain ⟨hmx,hv⟩ := Finset.mem_filter.mp hen
    obtain ⟨he,hvX⟩ := Finset.mem_filter.mp hmx
    have hs := hS i hi _ he
    obtain ⟨hvs,hnv⟩ : v∈S ∧ v∉X := by rcases hv with f|f <;> subst v <;> tauto
    let Y := insert v X
    have valid : Y∈S.powerset := Finset.mem_powerset.mpr (Finset.insert_subset hvs (Finset.mem_powerset.mp hX))
    have hmin := hbest Y valid
    have eq (j : I) := strip_insert_card (E j) X v
    have hmle j : m Y j ≤ m X j := by dsimp [m,Y]; have := eq j; omega
    have eqi : m Y i + d = m X i := eq i
    have hmpos : 0 < m X i := by omega
    have hgain : 1 < (D:ℝ) * (harmonic (m X i) - (harmonic (m Y i) : ℝ)) := by
      have hloss := harm_step (hmle i) hmpos
      have hd' : (m X i : ℝ) - (m Y i : ℝ) = (d:ℝ) := by exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (eqi.symm.trans (Nat.add_comm ..)))
      rw [hd'] at hloss
      have hb : (1:ℝ) < D * ((d:ℝ)/(m X i)) := by
        rw [← mul_div_assoc, lt_div_iff₀ (by exact_mod_cast hmpos), one_mul]; exact_mod_cast bad
      exact hb.trans_le (mul_le_mul_of_nonneg_left hloss (by positivity))
    have h_each j : 0 ≤ harmonic (m X j) - (harmonic (m Y j) : ℝ) := sub_nonneg.mpr (harm_mono (hmle j))
    have hsum := Finset.single_le_sum (f := fun j ↦ harmonic (m X j) - (harmonic (m Y j) : ℝ)) (fun j _ ↦ h_each j) hi
    rw [Finset.sum_sub_distrib] at hsum
    have hfinal := hgain.trans_le (mul_le_mul_of_nonneg_left hsum (by positivity))
    have hcard : Y.card = X.card + 1 := Finset.card_insert_of_notMem hnv
    simp only [f,hcard, Nat.cast_add,Nat.cast_one] at hmin
    linarith

lemma stripEdges_interedges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B X : Finset V) : stripEdges (G.interedges A B) X = G.interedges (A \ X) (B \ X) := by
  ext e; simp only [stripEdges,Finset.mem_filter,G.mem_interedges_iff,Finset.mem_sdiff]; tauto

/-- Graph version of simultaneous maximum-degree regularization. Take `J` to be the
ordered cluster pairs of interest. One may put `J := T.product T` or restrict to `i<j`. -/
theorem exists_strip_clusters {V ι : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : ι → Finset V) (J : Finset (ι × ι)) (S : Finset V)
    (hAS : ∀ i, A i ⊆ S) (D : ℕ) :
    ∃ X ⊆ S, (X.card : ℝ) ≤ D * J.card * (1+Real.log (S.card^2 : ℕ)) ∧
    ∀ i ∈ J, ∀ v,
    let E := G.interedges (A i.1 \ X) (A i.2 \ X)
    D * (incidentEdges E v).card ≤ E.card := by
  let E (i : ι × ι) := G.interedges (A i.1) (A i.2)
  have hS : ∀ i∈J, ∀ e∈E i, e.1∈S ∧ e.2∈S := by
    intro i hi e he; obtain ⟨hl,hr,-⟩ := G.mem_interedges_iff.mp he; exact ⟨hAS _ hl,hAS _ hr⟩
  have hM : ∀ i∈J, (E i).card ≤ S.card^2 := by
    intro i hi; trans (A i.1).card * (A i.2).card
    · apply G.card_interedges_le_mul
    · rw [pow_two]; gcongr <;> apply hAS
  simpa only [E,stripEdges_interedges] using exists_strip_balanced J E S hS D _ hM

end Erdos184.CFS
