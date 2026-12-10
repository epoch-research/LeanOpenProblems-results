import FormalConjecturesUtil

/-! ## Counting parametrized walks, paths and path extensions -/

open SimpleGraph Finset

open scoped Classical

namespace Erdos571.PathCount

variable {V : Type*} {G : SimpleGraph V} {k q : ℕ}

/-- A walk, indexed from `0` to `k`. Repeated vertices are allowed. -/
@[ext] structure Trace (G : SimpleGraph V) (k : ℕ) where
  atPos : Fin (k + 1) → V
  step : ∀ i : Fin k, G.Adj (atPos i.castSucc) (atPos i.succ)

noncomputable instance [Fintype V] : Fintype (Trace G k) := by
  classical
  exact Fintype.ofInjective Trace.atPos (fun _ _ h => Trace.ext h)

instance : CoeFun (Trace G k) (fun _ => Fin (k+1) → V) := ⟨Trace.atPos⟩

def seg (p : Trace G k) (a b : ℕ) (h : a+b ≤ k) : Trace G b where
  atPos i := p ⟨a+i.val, by omega⟩
  step i := p.step ⟨a+i.val, by omega⟩

@[simp] lemma seg_apply (p : Trace G k) (a b : ℕ) (h : a+b ≤ k) (i) :
    seg p a b h i = p ⟨a+i.val, by omega⟩ := rfl

@[simp] lemma seg_zero_self (p : Trace G k) : seg p 0 k (by omega) = p := by ext i; simp

def rev (p : Trace G k) : Trace G k where
  atPos i := p ⟨k-i.val, by omega⟩
  step i := by
    have h := (p.step ⟨k-1-i.val, by omega⟩).symm
    convert h using 2 <;> congr 1 <;> simp <;> omega

@[simp] lemma rev_apply (p : Trace G k) (i) : rev p i = p ⟨k-i.val, by omega⟩ := rfl
@[simp] lemma rev_rev (p : Trace G k) : rev (rev p) = p := by
  ext i; simp; congr; omega

abbrev first (p : Trace G k) := p (0 : Fin (k+1))
abbrev last (p : Trace G k) := p (Fin.last k)

/-- One-step extension. -/
def snoc (p : Trace G k) (z : V) (hz : G.Adj (last p) z) : Trace G (k+1) where
  atPos := Fin.snoc p.atPos z
  step i := by
    induction i using Fin.lastCases with
    | last => simpa using hz
    | cast j => simpa [←Fin.castSucc_succ] using p.step j

@[simp] lemma snoc_castSucc (p : Trace G k) (z : V) (hz : G.Adj (last p) z) (i) :
    snoc p z hz i.castSucc = p i := by simp [snoc]
@[simp] lemma snoc_last (p : Trace G k) (z : V) (hz : G.Adj (last p) z) :
    last (snoc p z hz) = z := by simp [last,snoc]

instance [Finite V] : Finite (Trace G k) := by
  classical
  let := Fintype.ofFinite V
  infer_instance

lemma seg_snoc (p : Trace G k) {z} (hz : G.Adj (last p) z) :
    seg (snoc p z hz) 0 k (by omega) = p := by
  ext i
  change (snoc p z hz).atPos ⟨0 + i.val, _⟩ = _
  simp only [zero_add]
  exact snoc_castSucc p z hz i

abbrev Starts (G : SimpleGraph V) (k : ℕ) (x : V) := {p : Trace G k // first p = x}

noncomputable def rootStepEquiv (x : V) :
    Starts G (k+1) x ≃ Σ p : Starts G k x, G.neighborSet (last p.val) where
  toFun P := ⟨⟨seg P.val 0 k (by omega), by simpa [first] using P.prop⟩,
    last P.val, by
      change G.Adj (P.val.atPos ⟨0 + k, _⟩) (last P.val)
      simp only [zero_add]
      exact P.val.step (Fin.last k)⟩
  invFun Q := ⟨snoc Q.1.val Q.2.val ((G.mem_neighborSet _ _).mp Q.2.prop), by simpa [first, snoc] using Q.1.prop⟩
  left_inv P := by
    apply Subtype.ext; ext i
    induction i using Fin.lastCases <;> simp [seg, snoc, last]; rfl
  right_inv Q := by
    obtain ⟨⟨p, hp⟩, ⟨z,hz⟩⟩ := Q
    have h : seg (snoc p z hz) 0 k (by omega) = p := seg_snoc p hz
    apply Sigma.ext (Subtype.ext h)
    apply (Subtype.heq_iff_coe_eq _).mpr
    · exact snoc_last p z hz
    · intro v
      change v ∈ G.neighborSet (last (seg (snoc p z hz) 0 k (by omega))) ↔ v ∈ G.neighborSet (last p)
      rw [h]

lemma starts_zero_card [Fintype V] (x : V) : Fintype.card (Starts G 0 x) = 1 := by
  classical
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨⟨fun _ => x, fun i => Fin.elim0 i⟩, rfl⟩, fun p => Subtype.ext <| Trace.ext (funext
    (fun i => by obtain rfl : i=0 := Fin.ext (by omega); exact p.prop))⟩

lemma starts_card_le [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (k : ℕ) (x : V) : Fintype.card (Starts G k x) ≤ D^k := by
  classical
  induction k with
  | zero => simp [starts_zero_card]
  | succ k ih =>
    rw [Fintype.card_congr (rootStepEquiv x), Fintype.card_sigma]
    calc _ ≤ ∑ _ : Starts G k x, D := sum_le_sum fun i _ =>
           (card_neighborSet_eq_degree ..).le.trans (hD _)
         _ ≤ _ := by simpa [pow_succ] using Nat.mul_le_mul_right D ih


lemma apply_eq_of_seg_eq {p q : Trace G k} {a b} (h : a+b ≤ k)
    (hsub : seg p a b h = seg q a b h) (i : Fin (k+1)) (h₁ : a ≤ i.val) (h₂ : i.val ≤ a+b) :
    p i = q i := by
  have h' := congrArg (fun r : Trace G b => r.atPos ⟨i.val-a, by omega⟩) hsub
  change p ⟨a+(i.val-a), _⟩ = q ⟨a+(i.val-a), _⟩ at h'
  have he : a+(i.val-a) = i.val := by omega
  simpa only [he] using h'

lemma first_seg (p : Trace G k) (a b : ℕ) (h : a+b ≤ k) :
    first (seg p a b h) = p ⟨a, by omega⟩ := by simp [first]
lemma last_seg (p : Trace G k) (a b : ℕ) (h : a+b ≤ k) :
    last (seg p a b h) = p ⟨a+b, by omega⟩ := rfl
lemma first_rev (p : Trace G k) : first (rev p) = last p := by simp [first, last, Fin.last]

/-- With the value on a whole subwalk prescribed, the number of extensions
is at most one maximum-degree factor per extra step. -/
lemma subtrace_extensions_le [Fintype V] [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) {a b k} (h : a+b ≤ k) (r : Trace G b) :
    Fintype.card {p : Trace G k // seg p a b h = r} ≤ D^(k-b) := by
  classical
  let T := {p : Trace G k // seg p a b h = r}
  let f : T → Starts G a (first r) × Starts G (k-(a+b)) (last r) := fun p =>
    (⟨rev (seg p.val 0 a (by omega)), by
       simp only [first_rev, last_seg, zero_add]; simpa only [first_seg] using congrArg first p.prop⟩,
     ⟨seg p.val (a+b) (k-(a+b)) (by omega), by rw [first_seg]; simpa only [last_seg] using congrArg last p.prop⟩)
  have hf : Function.Injective f := by
    intro P Q he
    have he₁ := congrArg (fun z => z.1.val) he
    have he₂ := congrArg (fun z => z.2.val) he
    change rev (seg P.val 0 a (by omega)) = rev (seg Q.val 0 a (by omega)) at he₁
    change seg P.val (a+b) (k-(a+b)) (by omega) = seg Q.val (a+b) (k-(a+b)) (by omega) at he₂
    replace he₁ := congrArg rev he₁
    simp only [rev_rev] at he₁
    apply Subtype.ext; ext i
    rcases le_or_gt i.val a with hi|hi
    · exact apply_eq_of_seg_eq (by omega) he₁ i (by omega) (by omega)
    · rcases le_or_gt i.val (a+b) with hi'|hi'
      · exact apply_eq_of_seg_eq (by omega) (P.prop.trans Q.prop.symm) i (by omega) hi'
      · exact apply_eq_of_seg_eq (by omega) he₂ i (by omega) (by omega)
  calc
    Fintype.card T ≤ _ := Fintype.card_le_of_injective f hf
    _ = _ := Fintype.card_prod ..
    _ ≤ D^a * D^(k-(a+b)) := Nat.mul_le_mul (starts_card_le hD ..) (starts_card_le hD ..)
    _ = D^(k-b) := by rw [← pow_add, show a+(k-(a+b))=k-b by omega]

lemma point_extensions_le [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {k} (i : Fin (k+1)) (hi : 0 < i.val) (x y : V) :
    Fintype.card {p : Starts G k x // p.val i = y} ≤ D^(k-1) := by
  classical
  let T := {p : Starts G k x // p.val i = y}
  let f : T → Starts G (i.val-1) x × Starts G (k-i.val) y := fun p =>
    (⟨seg p.val.val 0 (i.val-1) (by omega), by rw [first_seg]; exact p.val.prop⟩,
     ⟨seg p.val.val i.val (k-i.val) (by omega), by rw [first_seg]; exact p.prop⟩)
  have hf : Function.Injective f := by
    intro P Q he
    have he₁ := congrArg (fun z => z.1.val) he
    have he₂ := congrArg (fun z => z.2.val) he
    change seg P.val.val 0 (i.val-1) (by omega) = seg Q.val.val 0 (i.val-1) (by omega) at he₁
    change seg P.val.val i.val (k-i.val) (by omega) = seg Q.val.val i.val (k-i.val) (by omega) at he₂
    apply Subtype.ext; apply Subtype.ext; ext t
    rcases lt_or_ge t.val i.val with ht|ht
    · exact apply_eq_of_seg_eq (by omega) he₁ t (by omega) (by omega)
    · exact apply_eq_of_seg_eq (by omega) he₂ t ht (by omega)
  calc Fintype.card T ≤ _ := Fintype.card_le_of_injective f hf
       _ = _ := Fintype.card_prod ..
       _ ≤ D^(i.val-1)*D^(k-i.val) := Nat.mul_le_mul (starts_card_le hD ..) (starts_card_le hD ..)
       _ = D^(k-1) := by rw [←pow_add, show i.val-1+(k-i.val)=k-1 by omega]


lemma starts_card_ge [Fintype V] [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (k : ℕ) (x : V) : d^k ≤ Fintype.card (Starts G k x) := by
  classical
  induction k with
  | zero => simp [starts_zero_card]
  | succ k ih =>
    rw [Fintype.card_congr (rootStepEquiv x), Fintype.card_sigma]
    calc d^(k+1) ≤ Fintype.card (Starts G k x)*d := by simpa [pow_succ] using Nat.mul_le_mul_right d ih
         _ = ∑ _ : Starts G k x, d := by simp
         _ ≤ _ := sum_le_sum (fun p _ => (hd _).trans (card_neighborSet_eq_degree _ _).ge)

lemma card_trace_ge [Fintype V] [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (k : ℕ) : Fintype.card V * d^k ≤ Fintype.card (Trace G k) := by
  classical
  calc _ = ∑ _ : V, d^k := by simp
       _ ≤ ∑ x : V, Fintype.card (Starts G k x) := sum_le_sum fun x _ => starts_card_ge hd _ _
       _ = Fintype.card (Σ x : V, Starts G k x) := Fintype.card_sigma.symm
       _ = _ := Fintype.card_congr (Equiv.sigmaFiberEquiv first)

lemma card_trace_le [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (k : ℕ) : Fintype.card (Trace G k) ≤ Fintype.card V * D^k := by
  classical
  calc _ = Fintype.card (Σ x : V, Starts G k x) := Fintype.card_congr (Equiv.sigmaFiberEquiv first).symm
       _ = ∑ x : V, Fintype.card (Starts G k x) := Fintype.card_sigma
       _ ≤ ∑ _ : V, D^k := sum_le_sum fun x _ => starts_card_le hD _ _
       _ = _ := by simp

lemma starts_hitting_le [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (k : ℕ) (x : V) (Y : Finset V) :
    #{p : Starts G k x | ∃ i : Fin k, p.val i.succ ∈ Y} ≤ Y.card*k*D^(k-1) := by
  classical
  let B (y : V) (i : Fin k) := univ.filter (fun p : Starts G k x => p.val i.succ = y)
  have hB (y : V) (i : Fin k) : (B y i).card ≤ D^(k-1) := by
    simpa only [B, Fintype.card_subtype] using point_extensions_le hD i.succ (by simp) x y
  have hsub : (univ.filter fun p : Starts G k x => ∃ i : Fin k, p.val i.succ ∈ Y) ⊆ Y.biUnion (fun y => univ.biUnion (B y)) := by
    intro p hp
    obtain ⟨i,hi⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨_,hi, mem_biUnion.mpr ⟨i,mem_univ _,by simp [B]⟩⟩
  calc _ ≤ _ := card_le_card hsub
       _ ≤ ∑ y ∈ Y, #(univ.biUnion (B y)) := card_biUnion_le
       _ ≤ ∑ _ ∈ Y, k*D^(k-1) := by
         apply sum_le_sum; intro y _
         calc _ ≤ ∑ i : Fin k, #(B y i) := card_biUnion_le
              _ ≤ ∑ _ : Fin k, D^(k-1) := sum_le_sum fun i _ => hB _ _
              _ = _ := by simp
       _ = _ := by simp [mul_assoc]

lemma subtrace_lift_le [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {k a b} (h : a+b ≤ k) (B : Finset (Trace G b)) :
    #{p : Trace G k | seg p a b h ∈ B} ≤ B.card * D^(k-b) := by
  classical
  rw [←sum_card_fiberwise_eq_card_filter]
  calc _ ≤ ∑ _ ∈ B, D^(k-b) := sum_le_sum fun p _ => by
         simpa only [Fintype.card_subtype] using subtrace_extensions_le hD h p
       _ = _ := by simp

end Erdos571.PathCount
