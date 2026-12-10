import Submission.Proof.FiberSweepMovie

/-! Finite sampled-gap partition theorem for a family of oriented edit tapes.
Keys include the window. The cap concerns actual distinct marks; no estimate
on all possible occupants of a four-dimensional open cell is used. -/
namespace Research104.FiberSweep
noncomputable section
open Finset
open scoped Classical
variable {G M X J : Type*} [Fintype G] [Fintype M] [Fintype X] [Fintype J]

/-- `whereAt` are the actual abscissas (a sign may instead have its own tape).
The mark on the incoming slice nominates two labels of one consecutive block.
`uniqueSite` uses only that a graph has a single value at a base and that sites
are distinct. There is no probability, bill, bin, or visit premise here. -/
structure Drawing (G M X J : Type*) where
  whereAt : M → X
  window : X → J
  finish : J → List G
  movie : ∀ j, Movie G (finish j)
  slice : X → List G
  present : ∀ x, slice x ∈ (movie (window x)).states
  mark : M → Mark G
  incoming : ∀ m, (mark m).word=slice (whereAt m)
  nodup : ∀ x, (slice x).Nodup
  uniqueSite : ∀ m n, whereAt m=whereAt n → (mark m).a=(mark n).a → m=n

namespace Drawing
variable (T : Drawing G M X J)

def bin (s : Bits G) (H : ℕ) (j : J) (k : Option G) :=
  univ.filter fun i => T.window (T.whereAt i)=j ∧ (T.mark i).key s=k ∧ (T.mark i).Keep s H

def lost (s : Bits G) (H : ℕ) := univ.filter fun i => ¬(T.mark i).Keep s H

omit [Fintype G] [Fintype X] [Fintype J] in
theorem assigned (s : Bits G) (H : ℕ) (i : M) :
    i ∉ T.lost s H ↔ i ∈ T.bin s H (T.window (T.whereAt i)) ((T.mark i).key s) := by simp [lost,bin]

omit [Fintype G] [Fintype X] [Fintype J] in
theorem unique_bin (s : Bits G) (H : ℕ) {i : M} {j j' : J} {k k' : Option G}
    (h : i ∈ T.bin s H j k) (h' : i ∈ T.bin s H j' k') : j=j' ∧ k=k' := by
  simp [bin] at h h'; exact ⟨h.1.symm.trans h'.1,h.2.1.symm.trans h'.2.1⟩

omit [Fintype G] [Fintype X] [Fintype J] in
theorem both_used (s : Bits G) (H : ℕ) {i : M} {j : J} {k : Option G} (h : i ∈ T.bin s H j k) :
    (k,(T.mark i).a) ∈ (T.movie j).used s ∧ (k,(T.mark i).b) ∈ (T.movie j).used s := by
  obtain ⟨rfl,rfl,ok⟩ := (mem_filter.mp h).2
  have hv := (T.mark i).visitors ok
  have sub : draw s none (T.mark i).word ⊆ (T.movie (T.window (T.whereAt i))).used s := by
    rw [T.incoming]; exact subset_biUnion_of_mem _ (T.present (T.whereAt i))
  exact ⟨sub hv.1,sub hv.2⟩

omit [Fintype G] [Fintype J] in
theorem capacity (s : Bits G) (t H : ℕ) (width : ∀ j, (univ.filter fun x => T.window x=j).card ≤ t)
    (j : J) (k : Option G) : (T.bin s H j k).card ≤ H*t := by
  let B := T.bin s H j k
  have cap (x : X) : (B.filter fun m => T.whereAt m=x).card ≤ H := by
    rw [←card_range H]; apply card_le_card_of_injOn (fun m => (T.mark m).slot s)
    · intro m hm; exact mem_range.mpr (mem_filter.mp (mem_filter.mp hm).1).2.2.2.2
    · intro m hm n hn e
      obtain ⟨bm,xm⟩ := mem_filter.mp hm; obtain ⟨bn,xn⟩ := mem_filter.mp hn
      have hm' := (mem_filter.mp bm).2; have hn' := (mem_filter.mp bn).2
      have hx := xm.trans xn.symm
      exact T.uniqueSite _ _ hx ((T.mark m).same_left (T.mark n) s
        (by rw [T.incoming,T.incoming,hx]) (T.incoming m ▸ T.nodup _) (hm'.2.1.trans hn'.2.1.symm) e)
  have cover : B.image T.whereAt ⊆ univ.filter fun x => T.window x=j := by
    intro x hx; obtain ⟨m,hm,rfl⟩ := mem_image.mp hx; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2.1⟩
  exact (card_le_mul_card_image B H fun x _ => cap x).trans (Nat.mul_le_mul_left _ ((card_le_card cover).trans (width j)))

def visitBill (p : ℝ) := ∑ j, (T.movie j).budget p

def tieBill := ∑ i, (T.mark i).block.length

def lossBill (p : ℝ) (H : ℕ) := T.tieBill*p + Fintype.card M*(1-p)^H

omit [Fintype X] [Fintype J] in
theorem expected_loss (H : ℕ) {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    mean p (fun s => ((T.lost s H).card : ℝ)) ≤ T.lossBill p H := by
  simp only [lost,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_not,mean_sum]
  calc
    _ ≤ ∑ i, (((T.mark i).block.length : ℝ)*p+(1-p)^H) := sum_le_sum fun i _ =>
      (T.mark i).mean_loss (T.incoming i ▸ T.nodup _) H hp h1
    _ = _ := by simp [lossBill,tieBill,sum_add_distrib,←sum_mul]

omit [Fintype M] [Fintype X] in
theorem expected_visits {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    mean p (fun s => ∑ j, (((T.movie j).used s).card : ℝ)) ≤ T.visitBill p := by
  rw [mean_sum]; exact sum_le_sum fun j _ => (T.movie j).mean_used hp h1

/-- A single sample gives BOTH estimates and all deterministic caps. After
`p=1/t, H=K*t`, the tail is at most `exp(-K)`. -/
theorem partition (t H : ℕ) (width : ∀ j, (univ.filter fun x => T.window x=j).card ≤ t)
    {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    ∃ s : Bits G, ((T.lost s H).card : ℝ) ≤ 2*(T.lossBill p H+1) ∧
      (∑ j, (((T.movie j).used s).card : ℝ)) ≤ 2*(T.visitBill p+1) ∧
      (∀ j k, (T.bin s H j k).card ≤ H*t) ∧
      ∀ j k i, i ∈ T.bin s H j k → (k,(T.mark i).a) ∈ (T.movie j).used s ∧
        (k,(T.mark i).b) ∈ (T.movie j).used s := by
  have hl := T.expected_loss H hp h1; have hv := T.expected_visits hp h1
  have nonnegMean (f : Bits G → ℝ) (h : ∀ s, 0 ≤ f s) : 0 ≤ mean p f := by
    rw [←mean_const (G := G) p 0]; exact mean_le hp.le h1 h
  obtain ⟨s,a,b⟩ := simultaneous hp.le h1 _ _ (fun _ => Nat.cast_nonneg _) (fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
    hl hv ((nonnegMean _ (fun _ => Nat.cast_nonneg _)).trans hl) ((nonnegMean _ (fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans hv)
  exact ⟨s,a,b,T.capacity s t H width,fun _ _ _ => T.both_used s H⟩

end Drawing

theorem clipped_tail {t : ℕ} (ht : 0<t) (K : ℕ) :
    (1-(t:ℝ)⁻¹)^(K*t) ≤ Real.exp (-(K:ℝ)) := by
  by_cases hk : K=0
  · simp [hk]
  · have h := Real.one_sub_div_pow_le_exp_neg (n := K*t) (t := (K:ℝ)) (by exact_mod_cast Nat.le_mul_of_pos_right K ht)
    have eq : (K:ℝ) / ((K:ℝ)*t) = (t:ℝ)⁻¹ := by field_simp
    simpa [eq] using h

end
end Research104.FiberSweep
