import Submission.R970.PhysicalRosserTree

/-! # From the literal descending prime test to the finite bin tree
`NearLegal` ignores only a possible failure at the very last position.
Thus it simultaneously includes the true support and every first-stopped
even tuple. A prefix of a `NearLegal` word remains `NearLegal`. -/
namespace PhysicalRosser
open Finset Real
noncomputable section

def ell (l : List ℕ) := (l.map b).sum
@[simp] lemma ell_nil : ell []=0 := rfl
@[simp] lemma ell_cons (p) (l : List ℕ) : ell (p::l)=b p+ell l := rfl
@[simp] lemma ell_rev (l : List ℕ) : ell l.reverse=ell l := by simp [ell,List.map_reverse]
lemma ell_nn (l : List ℕ) : 0 ≤ ell l := by induction l with | nil => rfl | cons _ _ ih => exact add_nonneg (log_natCast_nonneg _) ih
lemma ell_prod {l : List ℕ} (h : ∀ p∈l, 0 < p) : ell l=b l.prod := by
  induction l with
  | nil => simp [b]
  | cons p l ih =>
    have ht := fun q hq => h q (List.mem_cons_of_mem p hq)
    simp only [ell_cons,ih ht,List.prod_cons,b,Nat.cast_mul]
    rw [log_mul (Nat.cast_ne_zero.mpr (h p (.head _)).ne') (Nat.cast_ne_zero.mpr (List.prod_pos ht).ne')]

/-- A literal physical predicate (descending order of selection) at real level D. -/
def Legal (D : ℝ) (v : List ℕ) := ∀ (a : List ℕ) (p : ℕ) (t : List ℕ), v=a++p::t → Even (a.length+1) → (a.prod:ℝ)*(p:ℝ)^3  ≤  D
def NearLegal (D : ℝ) (v : List ℕ) := ∀ (a : List ℕ) (p : ℕ) (t : List ℕ), v=a++p::t → Even (a.length+1) → t ≠ [] → (a.prod:ℝ)*(p:ℝ)^3  ≤  D
def FirstStop (D : ℝ) (v : List ℕ) := ∃ (a : List ℕ) (p : ℕ), v=a++[p] ∧ Legal D a ∧ Even (a.length+1) ∧ D  <  (a.prod:ℝ)*(p:ℝ)^3

lemma Legal.near {D v} (h : Legal D v) : NearLegal D v := fun a p t e k _ => h a p t e k
lemma NearLegal.prefix {D : ℝ} {v s : List ℕ} (h : NearLegal D (v++s)) : NearLegal D v := by
  intro a p t he ho hn; apply h a p (t++s) (by simp [he]) ho; exact fun hh => hn (List.append_eq_nil_iff.mp hh).1
lemma FirstStop.near {D v} (h : FirstStop D v) : NearLegal D v := by
  obtain ⟨u,q,rfl,hu,_,_⟩ := h
  intro a p t he ho hn
  have he' : u=a++p::t.dropLast := by
    rw [← List.dropLast_concat_getLast hn] at he
    rw [← List.cons_append, ← List.append_assoc] at he
    simpa only [List.dropLast_concat] using congrArg List.dropLast he
  exact hu _ _ _ he' ho

private def nearLog (L : ℝ) (v : List ℕ) := ∀ (a : List ℕ) (p : ℕ) (t : List ℕ), v=a++p::t → Even (a.length+1) → t ≠ [] → ell a+3*b p ≤ L
private lemma near_log {D : ℝ} {v : List ℕ} (h : NearLegal D v) (hp : ∀ q∈v, 0 < q) : nearLog (log D) v := by
  intro a p t he ho hn
  have hq : 0 < p := hp p (by simp [he])
  have ha : ∀ q∈a, 0 < q := fun q hq => hp q (by simp [he,hq])
  have hh := h a p t he ho hn
  have h1 : (0:ℝ) < p := Nat.cast_pos.mpr hq; have h2 : (0:ℝ) < a.prod := Nat.cast_pos.mpr (List.prod_pos ha)
  have hlog := log_le_log (mul_pos h2 (pow_pos h1 3)) hh
  rw [log_mul h2.ne' (pow_ne_zero 3 h1.ne'),log_pow] at hlog
  rw [ell_prod ha]; simpa [b] using hlog
private lemma nearLog_prefix {L : ℝ} {v s : List ℕ} (h : nearLog L (v++s)) : nearLog L v := by
  intro a p t he ho hn; apply h a p (t++s) (by simp [he]) ho; exact fun hh => hn (List.append_eq_nil_iff.mp hh).1

/-- The reversed odd word: the constraint at `q` is the product of the
already-selected *larger* primes times `q^3`, in log coordinates. -/
inductive OddWord (L : ℝ) : List ℕ → Prop
  | last (p : ℕ) : OddWord L [p]
  | pair (p q : ℕ) (l : List ℕ) : OddWord L l → ell l+3*b q ≤ L → OddWord L (p::q::l)
lemma OddWord.nonempty {L l} (h : OddWord L l) : l ≠ [] := by cases h  <;> simp
private lemma odd_of_near {L l} (hn : nearLog L l.reverse) (ho : Odd l.length) : OddWord L l := by
  induction l using List.twoStepInduction with
  | nil => simp at ho
  | singleton p => exact .last p
  | cons_cons p q l ih _ =>
    have hn' : nearLog L (l.reverse++[q,p]) := by simpa [List.reverse_cons,List.append_assoc] using hn
    have hlen : Odd l.length := by rw [Nat.odd_iff] at ho ⊢; simp at ho; omega
    have ht := hn' l.reverse q [p] rfl (by rw [Nat.even_iff,List.length_reverse]; rw [Nat.odd_iff] at hlen; omega) (by simp)
    exact .pair p q l (ih (nearLog_prefix hn') hlen) (by simpa only [ell_rev] using ht)

variable {L : ℝ} (A : Pool L) (B : Bins)
private lemma nonempty_big {l : List ℕ} (hn : l  ≠  []) (h : ∀ q∈l, B.R ≤ q) : 1  ≤  ell l := by
  rcases l with _ | ⟨p,l⟩; contradiction
  simpa only [ell_cons] using (show 1 ≤ b p+ell l by linarith [B.bbig (h p (.head _)),ell_nn l])

/-- Backward constraints, order and terminal window force membership in an
actual live pair. The final logarithm is allowed anywhere in a closed unit slab. -/
private lemma split_pair {Y : ℝ} {m p q : ℕ} {l : List ℕ} (hm : B.R ≤ m) (hl : l ≠ [])
    (hr : ∀ i∈p::q::l, m < i) (hP : ∀ i∈p::q::l, i∈A.s)
    (hs : (p::q::l).Pairwise (·  <  ·)) (hcut : ell l+3*b q ≤ L)
    (hlo : L ≤ Y+ell (p::q::l)) (hhi : Y+ell (p::q::l) ≤ L+1) :
    p∈outP A Y m ∧ q∈inP A Y p := by
  have hp := hr p (.head _); have hq := hr q (by simp)
  have hpq := (List.pairwise_cons.mp hs).1 q (by simp)
  have hlog := B.bmono (hm.trans hp.le) hpq.le
  have hone := nonempty_big B hl (fun i hi => (hm.trans_lt (hr i (by simp [hi]))).le)
  simp only [ell_cons] at hlo hhi
  exact ⟨mem_filter.mpr ⟨hP _ (.head _),hp,by linarith,by linarith⟩,
         mem_filter.mpr ⟨hP _ (by simp),hpq,by linarith⟩⟩

private lemma prod_mem_walks {n m : ℕ} {l : List ℕ} {Y : ℝ} (hm : B.R ≤ m) (h : OddWord L l)
    (hn : l.length ≤ n) (hr : ∀ i∈l, m < i) (hP : ∀ i∈l, i∈A.s)
    (hs : l.Pairwise (·  <  ·)) (hlo : L ≤ Y+ell l) (hhi : Y+ell l ≤ L+1) : l.prod ∈ walks A n Y m := by
  induction n generalizing m l Y with
  | zero => have := h.nonempty; simp_all
  | succ n ih =>
    rw [walks]
    cases h with
    | last p =>
      apply mem_union_left; simp only [List.prod_cons,List.prod_nil,mul_one]
      exact mem_filter.mpr ⟨hP _ (.head _),hr _ (.head _),by simp at hlo; linarith,by simp at hhi; linarith⟩
    | pair p q l h hcut =>
      obtain ⟨hp,hq⟩ := split_pair A B hm h.nonempty hr hP hs hcut hlo hhi
      obtain ⟨_,hqord⟩ := List.pairwise_cons.mp hs
      obtain ⟨hqt,ht⟩ := List.pairwise_cons.mp hqord
      have H := ih (m:=q) (Y:=Y+b p+b q) (hm.trans (hr q (by simp)).le) h
        (by simp at hn; omega) hqt (fun i hi => hP i (by simp [hi])) ht
        (by simp only [ell_cons] at hlo; linarith) (by simp only [ell_cons] at hhi; linarith)
      exact mem_union_right _ (mem_joinS hp (mem_joinS hq H))

private lemma prod_mem_branches {n m p q : ℕ} {l : List ℕ} {Y : ℝ} (hm : B.R ≤ m)
    (h : OddWord L (p::q::l)) (hn : l.length ≤ n) (hr : ∀ i∈p::q::l, m < i) (hP : ∀ i∈p::q::l, i∈A.s)
    (hs : (p::q::l).Pairwise (·  <  ·)) (hlo : L ≤ Y+ell (p::q::l)) (hhi : Y+ell (p::q::l) ≤ L+1) :
    (p::q::l).prod ∈ branches A Y m (walks A n) := by
  cases h with
  | pair _ _ _ h hcut =>
    obtain ⟨hp,hq⟩ := split_pair A B hm h.nonempty hr hP hs hcut hlo hhi
    obtain ⟨hqt,ht⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp hs).2
    refine mem_joinS hp (mem_joinS hq ?_)
    exact prod_mem_walks A B (hm.trans (hr q (by simp)).le) h hn hqt (fun i hi => hP i (by simp [hi])) ht
        (by simp only [ell_cons] at hlo; linarith) (by simp only [ell_cons] at hhi; linarith)

/-- Every ascending rough word whose reverse is physically legal except
possibly at the final step maps into the finite shell majorant. -/
theorem rough_mem {D H : ℝ} (hL : log D=L) (hH : 0  ≤  H) {l : List ℕ} (h : NearLegal D l.reverse)
    (hr : ∀ i∈l, B.R < i) (hP : ∀ i∈l, i∈A.s) (hs : l.Pairwise (·  <  ·))
    (hlo : L ≤ H+ell l) (hhi : H+ell l ≤ L+1) : l.prod ∈ roughBox A B A.s.card H := by
  have hlen : l.length  ≤  A.s.card := by
    rw [← List.toFinset_card_of_nodup hs.nodup]; exact card_le_card (fun p hp => hP p (List.mem_toFinset.mp hp))
  have hg : nearLog L l.reverse := hL ▸ near_log h (fun p hp => (A.prime p (hP p (List.mem_reverse.mp hp))).pos)
  have hone (hk : L/2  ≤  H) : 1∈shortP A B H := by simp [shortP,hk]
  have hp (p) (h : p∈l) (hb : L/2-H ≤ b p) : p∈shortP A B H :=
    mem_union_left _ (mem_filter.mpr ⟨hP _ h,hr _ h,hb⟩)
  rcases l with _ | ⟨p, _ | ⟨q,_ | ⟨r,l⟩⟩⟩
  · simp only [ell_nil] at hlo; have hk : L/2 ≤ H := by linarith
    exact mem_union_left _ (mem_union_left _ (by simpa [shortBox] using mem_joinS (g:=fun _ => shortP A B H) (hone hk) (hone hk)))
  · have hc := A.cap p (hP p (by simp)); simp only [ell_cons,ell_nil,add_zero] at hlo
    have hk : L/2 ≤ H := by linarith
    have hmem := hp p (by simp) (by linarith [show 0 ≤ b p from log_natCast_nonneg p] : L/2-H ≤ b p)
    exact mem_union_left _ (mem_union_left _ (mem_joinS hmem (hone hk)))
  · have hc := A.cap p (hP p (by simp)); have hc' := A.cap q (hP q (by simp))
    simp only [ell_cons,ell_nil,add_zero] at hlo
    have H := mem_joinS (g:=fun _ => shortP A B H) (hp p (by simp) (by linarith)) (hp q (by simp) (by linarith))
    exact mem_union_left _ (mem_union_left _ (by simpa [shortBox] using H))
  · by_cases ho : Odd (p::q::r::l).length
    · apply mem_union_left; apply mem_union_right; refine prod_mem_branches A B le_rfl (odd_of_near hg ho) ?_ hr hP hs hlo hhi
      simp at hlen ⊢; omega
    · have ht : nearLog L (q::r::l).reverse := nearLog_prefix (by simpa only [List.reverse_cons] using hg : nearLog L ((q::r::l).reverse ++ [p]))
      have ho' : Odd (q::r::l).length := by rw [Nat.odd_iff] at ho ⊢; simp only [List.length_cons] at ho ⊢; omega
      apply mem_union_right; apply mem_joinS (mem_filter.mpr ⟨hP p (.head _),hr p (.head _)⟩)
      apply prod_mem_branches A B (hr p (.head _)).le (odd_of_near ht ho')
      · simp at hlen; omega
      · exact (List.pairwise_cons.mp hs).1
      · exact fun i hi => hP i (.tail _ hi)
      · exact (List.pairwise_cons.mp hs).2
      · simp only [ell_cons,add_assoc] at hlo ⊢; exact hlo
      · simp only [ell_cons,add_assoc] at hhi ⊢; exact hhi

end
end PhysicalRosser
